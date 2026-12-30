#!/usr/bin/env python3
"""manager.py -- the run of the SD_590_0 solver on the GPUs of the platform: one container and one program
per GPU, every program with a seed of its own.

The queue answers a request at once when it has no GPU ("cannot get slot"; the container it created stays in
state Created for good), or it gives no answer for a while when GPUs are being released (the container is
then Created too, but starts later when the queue gives it a GPU).  So the manager keeps one request with the
platform for every card without a GPU: about one every two seconds while the queue answers that it is full,
and one per card at once as long as it gives no answer or gives GPUs.  A container of ours that starts is
taken up by its name.  A solver that ends without an answer is started again in its container.  When a
program returns an answer, the manager reads it back and checks it against H and s of the instance itself;
only then does it stop every program, which gives the GPUs back.

usage (on the platform's development machine):
    cd /work/run && nohup python3 -I -u manager.py [cards] [a] [lam] [J] > manager.out 2>&1 < /dev/null &

Files under /work/run: manager.log, status.json (the whole run, rewritten every five seconds), cards/ (per
card: the logs of its requests and setup, its last status), answers/ (the output of a card that reported
an answer), RESULT.json (when the run is over), STOP (create this file to stop the run), pkg/ (the program
package, unpacked: the manager takes the instance and the check from it)."""
import glob
import json
import os
import subprocess
import sys
import tarfile
import threading
import time
from concurrent.futures import ThreadPoolExecutor

N = int(sys.argv[1]) if len(sys.argv) > 1 else 32
A = int(sys.argv[2]) if len(sys.argv) > 2 else 20
LAM = int(sys.argv[3]) if len(sys.argv) > 3 else 14
J = int(sys.argv[4]) if len(sys.argv) > 4 else 12
RUN = os.environ.get("RUN_DIR") or "/work/run"     # another directory only for a dry run with a stand-in for docker
IMG = os.environ.get("RUN_IMG", "pytorch:24.08-py3")
QUEUE = os.environ.get("RUN_QUEUE", "")
LIFE = int(float(os.environ.get("RUN_LIFE_DAYS", "16") or 16) * 86400)   # the platform cancels a container at the time in this label (16 days were accepted on 2026-12-13)
INST = os.environ.get("RUN_INST") or "instances/SD_590/SD_590_0"
PKG = os.path.join(RUN, "pkg")
PAUSE = float(os.environ.get("RUN_PAUSE", "0.5"))   # seconds between two requests while the queue is full
RUN_TIMEOUT = 120                                # seconds the manager waits for the queue's answer to one request
MONITOR = 5.0                                    # seconds between two looks at the cards
PATIENCE = 300.0                                 # seconds: a container that takes no commands, a solver whose rounds do not change
PENDING_MAX = 900.0                              # seconds a request without an answer stays with the platform before it is made again
DEAD_WAIT = float(os.environ.get("RUN_DEAD_WAIT", "15.0"))   # seconds a solver must be reported dead before it is restarted
ENV = dict(os.environ)
FULL = ("cannot get slot", "Not enough resources")     # the queue's answer to a request that gets no GPU
ALIVE = "pgrep -f '[p]roj_gpu.py solve' >/dev/null; rc=$?; [ $rc -eq 0 ] && echo alive || { [ $rc -eq 1 ] && echo dead || echo err; }"      # tri-state check inside the container (the pattern does not match this command line itself)
LOCK = threading.RLock()                          # one lock for the tables; a thread may take it more than once (a removal is started inside a look at the cards)
BUSY = set()                                     # cards whose container is being removed
INFLIGHT = set()                                 # cards whose request is with the queue
SETUPS = set()                                   # cards whose program is being put into the container
CHILDREN = set()                                 # the docker commands started by the manager
FULL_UNTIL = 0.0                                 # no request is made before this time (the queue has just said that it is full)
OVER = threading.Event()                         # the run is over: no request is made any more
OPEN = False                                     # the queue gives GPUs or leaves requests unanswered (otherwise one request at a time)


def docker(*args, timeout=120, data=None):
    """(return code, output) of a docker command; `data` is sent to its standard input"""
    p = subprocess.Popen(["docker"] + list(args), env=ENV, stdin=(subprocess.PIPE if data is not None else subprocess.DEVNULL),
                         stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    with LOCK:
        CHILDREN.add(p)
    try:
        out, _ = p.communicate(input=data, timeout=timeout)
        return p.returncode, out.decode("utf-8", "replace")
    except subprocess.TimeoutExpired:
        p.kill()
        p.communicate()
        return 124, "timeout"
    finally:
        with LOCK:
            CHILDREN.discard(p)


def pool(fn, items):
    """fn over all the items at once"""
    items = list(items)
    if not items:
        return []
    with ThreadPoolExecutor(max_workers=len(items)) as ex:
        return list(ex.map(fn, items))


def log(msg):
    with open(os.path.join(RUN, "manager.log"), "a", encoding="utf-8") as f:
        f.write("%s %s\n" % (time.strftime("%Y-%m-%d %H:%M:%S"), msg))


def name(i):
    return "sd590c%d" % i


def status(i):
    """container state ('running', 'created', ...), '' if absent, or None on docker error/timeout"""
    rc, out = docker("inspect", "-f", "{{.State.Status}}", name(i), timeout=30)
    if rc == 0:
        return out.strip()
    lo = out.lower()
    if "no such object" in lo or "no such container" in lo:
        return ""
    return None


def card_file(i):
    return os.path.join(RUN, "cards", "c%d.json" % i)


def save_status(i, d):
    try:
        with open(card_file(i), "w", encoding="utf-8") as f:
            json.dump(d, f)
    except OSError:
        pass


def read_status(i):
    try:
        with open(card_file(i), encoding="utf-8") as f:
            return json.load(f)
    except (OSError, ValueError):
        return {}


def card_status(i):
    """the solver's status file inside the container"""
    rc, out = docker("exec", name(i), "cat", "/work/out/status.json", timeout=30)
    if rc != 0:
        return None
    try:
        return json.loads(out)
    except ValueError:
        return None


def alive(i):
    """'alive' or 'dead' if the container answered, or None when docker exec failed or timed out"""
    rc, out = docker("exec", name(i), "sh", "-c", ALIVE, timeout=30)
    if rc != 0:
        return None
    t = out.strip()
    return t if t in ("alive", "dead") else None


def gpu_uuid(i):
    rc, out = docker("exec", name(i), "nvidia-smi", "--query-gpu=uuid,name", "--format=csv,noheader", timeout=30)
    return out.strip().replace("\n", " ") if rc == 0 else "?"


def remove_later(i):
    """take a container away in the background"""
    with LOCK:
        BUSY.add(i)

    def run():
        docker("rm", "-f", name(i), timeout=180)
        with LOCK:
            BUSY.discard(i)
    threading.Thread(target=run, daemon=True).start()


def request(i):
    """ask the queue for a GPU for card i: 'running', 'pending' (no answer yet, or not started yet), 'full' or 'error'"""
    st0 = status(i)
    if st0 == "running":                  # safety belt: never remove a running GPU container
        return "running"
    if st0 is None:                       # docker inspect failed transiently: do not remove or create
        return "error"
    if st0:                               # the container of an earlier request: it has no GPU, or it would run
        docker("rm", "-f", name(i), timeout=60)
        for _ in range(20):
            if status(i) == "":
                break
            time.sleep(1)
    now = int(time.time())
    run_args = ["run", "-d", "--name", name(i), "--gpus", "1", "--cpus", "1", "--memory", "4g"]
    if QUEUE:
        run_args += ["--label", QUEUE]
    run_args += ["--label", "auto-cancel-at=%d" % (now + LIFE), IMG, "sleep", str(LIFE - 300)]
    rc, out = docker(*run_args, timeout=RUN_TIMEOUT)
    with open(os.path.join(RUN, "cards", "c%d.request.log" % i), "a", encoding="utf-8") as f:
        f.write("%s rc=%s %s\n" % (time.strftime("%m-%d %H:%M:%S"), rc, out.strip().replace("\n", " | ")[-300:]))
    if any(t in out for t in FULL):
        remove_later(i)                   # the queue is full: the leftover goes in the background
        return "full"
    if rc == 124:                         # the queue has not answered: its container may still start, and is then taken up by its name
        return "pending"
    if rc != 0:
        docker("rm", "-f", name(i), timeout=60)
        return "error"
    return "running" if status(i) == "running" else "pending"


def ready(i):
    """true when the container's pod takes commands (it does some seconds after the container is shown as running)"""
    rc, out = docker("exec", name(i), "sh", "-c", "echo ready", timeout=30)
    return rc == 0 and out.strip() == "ready"


def delivered(i):
    """true when the program package is in the container, whole"""
    rc, out = docker("exec", name(i), "stat", "-c", "%s", "/work/run.tgz", timeout=30)
    try:
        return rc == 0 and int(out.split()[0]) == os.path.getsize(os.path.join(RUN, "sd590_run.tgz"))
    except (ValueError, IndexError, OSError):
        return False


def deliver(i):
    """the program package into the container: with docker cp, or else its bytes through docker exec's input; it is
    checked that the file arrived whole"""
    prog = os.path.join(RUN, "sd590_run.tgz")
    rc, out = docker("cp", prog, name(i) + ":/work/run.tgz", timeout=120)
    if rc == 0 and delivered(i):
        return True, out
    with open(prog, "rb") as f:
        data = f.read()
    rc, out = docker("exec", "-i", name(i), "bash", "-c", "cat > /work/run.tgz", timeout=120, data=data)
    if not delivered(i):
        return False, (out + " the package did not arrive whole").strip()[-300:]
    return True, out


def start_solver(i):
    """the solver in the container of card i, with a seed of its own (taken from the time)"""
    solver = ("cd /work/sd590 && PROJ_FAST=1 PROJ_CARD=%d python3 -I -u proj_gpu.py solve %s /work/out --b 3 --a %d --lam %d --j %d "
              "--seed-time --status /work/out/status.json --max-sec %d > /work/out/solve.log 2>&1" % (i, INST, A, LAM, J, LIFE - 1200))
    rc4, o4 = docker("exec", "-d", name(i), "bash", "-c", solver, timeout=60)
    return rc4 == 0


def setup(i):
    """the program into the running container, then the solver (the image carries CuPy 13.2 and numpy 1.24)"""
    ok = docker("exec", name(i), "mkdir", "-p", "/work", timeout=60)[0] == 0   # the image has no /work
    o1 = "" if ok else "the container takes no commands yet"
    o2 = o4 = ""
    if ok:
        ok, o1 = deliver(i)
    if ok:
        cmd = "mkdir -p /work/sd590 /work/out && tar xzf /work/run.tgz -C /work/sd590 && python3 -c 'import cupy, numpy'"
        rc2, o2 = docker("exec", name(i), "bash", "-c", cmd, timeout=300)
        ok = rc2 == 0
    if ok:
        ok = start_solver(i)
        if not ok:
            o4 = "the solver could not be started"
    with open(os.path.join(RUN, "cards", "c%d.setup.log" % i), "a", encoding="utf-8") as f:
        f.write("setup %s\n%s\n%s\n%s\n" % (ok, o1[-300:], o2[-300:], o4))
    return ok


def stop_all():
    rc, out = docker("ps", "-aq", "--filter", "name=sd590c", timeout=60)
    ids = out.split()
    if ids:
        docker("rm", "-f", *ids, timeout=300)


def prepare():
    """the program package, unpacked: the manager takes the instance and the check from it"""
    if not os.path.exists(os.path.join(PKG, "proj_ref.py")):
        os.makedirs(PKG, exist_ok=True)
        with tarfile.open(os.path.join(RUN, "sd590_run.tgz"), "r:gz") as t:
            t.extractall(PKG)
    sys.path.insert(0, PKG)
    import numpy as np                                   # noqa: F401
    import proj_ref as ref
    return ref


def verify(k, ref):
    """the answer that card k wrote, against H and s of the instance: (valid, weight)"""
    files = sorted(glob.glob(os.path.join(RUN, "answers", "card%d" % k, "answer_*.txt")))
    if not files:
        return False, -1
    import numpy as np
    with open(files[0], "r", encoding="ascii") as f:
        digits = f.read().split()
    if not digits:
        return False, -1
    e = np.array([int(c) for c in digits[0]], dtype=np.uint8)
    H, s, w = ref.read_challenge(os.path.join(PKG, INST))[:3]
    return bool(ref.valid(H, s, e, w)), int(e.sum())


def one_request(tab, i):
    """the request of one card, and what becomes of it"""
    global FULL_UNTIL, OPEN
    r = request(i)
    now = time.time()
    text = None
    with LOCK:
        INFLIGHT.discard(i)
        c = tab[i]
        OPEN = r in ("running", "pending")       # the queue gives GPUs, or leaves requests unanswered: a request per card at once
        if r == "running":
            if c.get("state") != "running":       # taken up by its container in the meantime: nothing to change
                text = "the queue gave a GPU"
                tab[i] = {"state": "running", "since": now, "setup_failures": 0, "restarts": 0}
        elif r == "pending":
            if c.get("state") != "pending":
                tab[i] = {"state": "pending", "since": now}
                text = "the queue has not answered yet; the request stays with the platform"
        elif r == "full":
            FULL_UNTIL = max(FULL_UNTIL, now + PAUSE)
            tab[i] = {"not_before": now + 3.0}
        else:
            tab[i] = {"not_before": now + 30.0}
            text = "the request failed: see cards/c%d.request.log" % i
    if OVER.is_set() and r in ("running", "pending"):     # the run is over: what this request got is given back
        docker("rm", "-f", name(i), timeout=60)
    if text:
        log("card %d: %s" % (i, text))
        save_status(i, tab[i])


def requester(tab):
    """keeps one request with the queue for every card without a GPU"""
    full_logged = 0.0
    while not OVER.is_set():
        now = time.time()
        if now < FULL_UNTIL:
            if now - full_logged >= 900:
                waiting = len([i for i in tab if not tab[i].get("started")])
                log("queue full (%d cards without a GPU); one request every few seconds" % waiting)
                full_logged = now
            time.sleep(0.2)
            continue
        next_one = None
        with LOCK:
            if not OPEN and INFLIGHT:           # the queue has just refused a request: one request at a time, about every 2.5 seconds
                time.sleep(0.2)
                continue
            for i in range(1, N + 1):
                c = tab[i]
                if i in BUSY or i in INFLIGHT or c.get("started") or c.get("state") in ("running", "pending") or c.get("not_before", 0.0) > now:
                    continue
                INFLIGHT.add(i)
                next_one = i
                break
        if next_one is None:
            time.sleep(0.3)
            continue
        threading.Thread(target=one_request, args=(tab, next_one), daemon=True).start()
        time.sleep(0.1)


def one_setup(tab, i):
    """the program and the solver into the running container of one card"""
    ok = ready(i) and setup(i)
    with LOCK:
        SETUPS.discard(i)
        c = tab[i]
        if ok:
            c["started"] = True
            c["started_at"] = time.time()
        else:
            c["setup_failures"] = c.get("setup_failures", 0) + 1
    if ok:
        g = gpu_uuid(i)
        with LOCK:
            tab[i]["gpu"] = g
        log("card %d: solver started on %s" % (i, g))
        save_status(i, tab[i])


def finish(tab, res):
    """every docker command of the manager is ended and every container of the run removed, also one that a
    request still with the queue may create afterwards"""
    OVER.set()
    with LOCK:
        children = list(CHILDREN)
    for p in children:
        try:
            p.kill()
        except OSError:
            pass
    for wait in [float(x) for x in (os.environ.get("RUN_FINISH_WAITS") or "0,5,30,60").split(",")]:
        time.sleep(wait)
        stop_all()
    with open(os.path.join(RUN, "RESULT.json"), "w", encoding="utf-8", newline="\n") as f:
        json.dump(res, f, indent=1)
    log("run over: %s" % json.dumps(res)[:600])
    return 0 if res.get("found") else 1


def main():
    os.makedirs(os.path.join(RUN, "cards"), exist_ok=True)
    os.makedirs(os.path.join(RUN, "answers"), exist_ok=True)
    ref = prepare()
    log("manager started: up to %d cards, (b,a,lam,J) = (3,%d,%d,%d); containers cancelled by the platform after %.0f days" % (N, A, LAM, J, LIFE / 86400.0))
    tab = {i: read_status(i) for i in range(1, N + 1)}   # what the manager knows of every card
    for i in tab:                                        # of a manager before this one: its containers are looked at below
        if not tab[i].get("started"):
            tab[i] = {}
    threading.Thread(target=requester, args=(tab,), daemon=True).start()
    last_rounds, changed, warned, dead_since, dead_count = {}, {}, {}, {}, {}
    rejected_total = 0
    t_first = None
    last_monitor = 0.0
    while True:
        now = time.time()
        interval = max(MONITOR, 0.2 * len([i for i in tab if tab[i].get("started")]))   # two docker commands per card and look
        if now - last_monitor >= interval:
            last_monitor = now
            states = pool(status, range(1, N + 1))
            for i, st in zip(range(1, N + 1), states):
                if st is None:
                    continue                           # docker inspect failed or timed out: leave the card alone
                text = None
                with LOCK:
                    c = tab[i]
                    if c.get("started"):
                        if st != "running":            # the container of a started card is gone: the card is asked for again
                            text = "its container is %s; the card is asked for again" % (st or "absent")
                            tab[i] = {"not_before": time.time() + 2.0}
                            dead_since.pop(i, None)
                            dead_count.pop(i, None)
                    elif st == "running":
                        if c.get("state") != "running":
                            tab[i] = {"state": "running", "since": now, "setup_failures": 0, "restarts": 0}
                            if c.get("state") != "pending":
                                text = "its container is running (from the manager before, or from a request that was not answered); it is taken up"
                    elif st == "created":
                        if c.get("state") != "pending":
                            tab[i] = {"state": "pending", "since": now}      # a request in flight: nothing to report
                        elif now - c.get("since", now) > PENDING_MAX:
                            text = "the queue has not started its container in fifteen minutes; the request is made again"
                            remove_later(i)
                            tab[i] = {"not_before": time.time() + 3.0}
                    elif st == "exited" or st == "dead":
                        text = "its container is %s; it is taken away and asked for again" % st
                        remove_later(i)
                        tab[i] = {"not_before": time.time() + 2.0}
                    elif c.get("state") == "running" or (c.get("state") == "pending" and now - c.get("since", now) > 60.0):
                        text = "its container has disappeared; the card is asked for again"     # a request that was just refused is not reported
                        tab[i] = {"not_before": time.time() + 1.0}
                if text:
                    log("card %d: %s" % (i, text))
                    save_status(i, tab[i])
            # the program and the solver into the cards that have a GPU
            fresh = []
            with LOCK:
                for i in range(1, N + 1):
                    c = tab[i]
                    if c.get("state") == "running" and not c.get("started") and i not in SETUPS and i not in BUSY:
                        if now - c.get("since", now) > PATIENCE:
                            log("card %d: the container took no commands for five minutes; it is asked for again" % i)
                            remove_later(i)
                            tab[i] = {"not_before": time.time() + 2.0}
                        else:
                            SETUPS.add(i)
                            fresh.append(i)
            for i in fresh:
                threading.Thread(target=one_setup, args=(tab, i), daemon=True).start()
            # the solvers
            running = [i for i in range(1, N + 1) if tab[i].get("started")]

            def look(i):
                return card_status(i), alive(i)
            for i, (s, live) in zip(running, pool(look, running)):
                text = None
                maybe_restart = False
                t_now = time.time()
                with LOCK:
                    c = tab[i]
                    if s is not None:
                        c["solver"] = s
                    elif live == "dead" and not (c.get("solver") or {}).get("found"):
                        c["solver"] = None
                    if s is not None and s.get("rounds") != last_rounds.get(i):
                        last_rounds[i] = s["rounds"]
                        changed[i] = t_now
                    elif s is not None and not s.get("found") and not s.get("done") and t_now - changed.get(i, t_now) > PATIENCE \
                            and t_now - warned.get(i, 0) > PATIENCE:
                        warned[i] = t_now
                        text = "its number of rounds has not changed for five minutes"
                    if live == "alive":
                        dead_since.pop(i, None)
                        dead_count.pop(i, None)
                    elif live == "dead" and not (s is not None and s.get("found")) and t_now - c.get("started_at", 0) > 30:
                        dead_since.setdefault(i, t_now)
                        dead_count[i] = dead_count.get(i, 0) + 1
                        if dead_count[i] >= 2 and t_now - dead_since[i] >= DEAD_WAIT:
                            maybe_restart = True
                if text:
                    log("card %d: %s" % (i, text))
                if maybe_restart:
                    # Confirm once more outside LOCK that the solver is really dead and has not just written an answer
                    s2 = card_status(i)
                    if s2 is not None and s2.get("found"):
                        with LOCK:
                            tab[i]["solver"] = s2
                            dead_since.pop(i, None)
                            dead_count.pop(i, None)
                    elif alive(i) == "dead":
                        msg = None
                        do_start = False
                        with LOCK:
                            c = tab[i]
                            c["restarts"] = c.get("restarts", 0) + 1
                            if c["restarts"] <= 20:
                                msg = "its solver has ended without an answer (rounds %s); it is started again" % (None if s2 is None else s2.get("rounds"))
                                do_start = True
                            elif c["restarts"] == 21:
                                msg = "its solver ends at once, again and again; see cards/c%d.setup.log and its solve.log" % i
                        if msg:
                            log("card %d: %s" % (i, msg))
                        if do_start:
                            docker("exec", name(i), "sh", "-c", "rm -f /work/out/status.json /work/out/answer_*", timeout=60)
                            if alive(i) == "dead" and start_solver(i):
                                with LOCK:
                                    tab[i]["started_at"] = time.time()
                                    tab[i]["solver"] = None
                                    dead_since.pop(i, None)
                                    dead_count.pop(i, None)
            # the whole run
            solvers = [tab[i]["solver"] for i in running if tab[i].get("solver")]
            rounds = sum(s["rounds"] for s in solvers)
            rate = sum(s["rounds_per_s"] for s in solvers)
            need = max((s["expected_rounds"] for s in solvers), default=0.0)
            started = len(running)
            if started and not t_first:
                t_first = time.time()
            whole = {"time": time.strftime("%Y-%m-%d %H:%M:%S"), "cards": N, "params": [3, A, LAM, J],
                     "cards_started": started, "cards_without_gpu": N - started,
                     "cards_waiting": len([i for i in range(1, N + 1) if tab[i].get("state") == "pending"]),
                     "queue_full": bool(time.time() < FULL_UNTIL),
                     "solvers_reporting": len(solvers),
                     "rounds_done": rounds, "rounds_per_s": rate, "rounds_expected": need,
                     "fraction_done": (rounds / need) if need else 0.0,
                     "elapsed_s": (time.time() - t_first) if t_first else 0.0,
                     "remaining_s": ((need - rounds) / rate) if rate and need else None,
                     "seeds": sorted(set(s["seed"] for s in solvers)),
                     "gpus": sorted(set(tab[i].get("gpu", "?") for i in running)),
                     "solver_restarts": sum(tab[i].get("restarts", 0) for i in running), "answers_rejected": rejected_total}
            tmp = os.path.join(RUN, "status.json.tmp")
            with open(tmp, "w", encoding="utf-8", newline="\n") as f:
                json.dump(whole, f, indent=1)
            os.replace(tmp, os.path.join(RUN, "status.json"))
            for i in running:
                save_status(i, tab[i])
        # ---- an answer: read back and checked here before anything is stopped
        for k in [i for i in range(1, N + 1) if (tab[i].get("solver") or {}).get("found")]:
            dst = os.path.join(RUN, "answers", "card%d" % k)
            rc = 1
            for _ in range(3):
                rc, out = docker("cp", name(k) + ":/work/out", dst, timeout=300)
                if rc == 0:
                    break
                time.sleep(2)
            ok, weight = verify(k, ref) if rc == 0 else (False, -1)
            if ok:
                log("card %d found an answer of weight %d; it checks against H and s of the instance here: every program is stopped" % (k, weight))
                with open(os.path.join(RUN, "status.json"), encoding="utf-8") as f:
                    whole = json.load(f)
                return finish(tab, {"found": True, "verified": True, "weight": weight, "card": k, "seed": tab[k]["solver"].get("seed"),
                                    "rounds": tab[k]["solver"].get("rounds"), "answer_file": sorted(glob.glob(os.path.join(dst, "answer_*.txt"))),
                                    "whole": whole, "time": time.strftime("%Y-%m-%d %H:%M:%S")})
            rejected_total += 1
            log("card %d reported an answer that does not check against H and s here (weight %s, copy rc=%s): the run goes on and the card is started again" % (k, weight, rc))
            docker("exec", name(k), "sh", "-c", "rm -f /work/out/status.json /work/out/answer_*", timeout=60)
            with LOCK:
                tab[k]["solver"] = None
                tab[k]["restarts"] = tab[k].get("restarts", 0) + 1
                dead_since.pop(k, None)
                dead_count.pop(k, None)
            if alive(k) == "dead" and start_solver(k):
                with LOCK:
                    tab[k]["started_at"] = time.time()
        if os.path.exists(os.path.join(RUN, "STOP")):
            log("STOP file: every program is stopped")
            return finish(tab, {"found": False, "stopped": True})
        time.sleep(0.5)


if __name__ == "__main__":
    sys.exit(main())
