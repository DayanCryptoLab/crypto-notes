#!/usr/bin/env python3
"""proj_validate.py -- the whole validation of the projection-ISD GPU program on one card.

usage: python -I -u proj_validate.py [--quick] [--out DIR]

  A. rounds against the numpy reference (systematic form, lists, collisions, solutions), several parameters
  B. elimination self-check of the kernel
  C. end-to-end solves of planted instances; every answer is checked against H and s
  D. statistics without stopping: distinct solutions per round against the model's lower bound, the planted
     error's hit rate against the model's formula for one fixed solution
  E. prescribed rounds in which the planted error must be found
Every reported solution is checked against H and s with numpy.
"""
import argparse
import math
import os
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
sys.path.insert(0, HERE)
import proj_gpu as G        # noqa: E402
import proj_model as model  # noqa: E402
import proj_ref as ref       # noqa: E402

RESULTS = []
FAST = G.FAST


def gpu(H, s, w, prm, nblk):
    """the device with the kernel selected by the environment variable PROJ_FAST"""
    return G.Gpu(H, s, w, prm, nblk, fast=FAST)




def record(name, ok, detail):
    RESULTS.append((name, bool(ok)))
    print("%-44s %s  %s" % (name, "PASS" if ok else "FAIL", detail), flush=True)


def plant(m, w, seed, tag, outdir):
    H, s, e = ref.plant(m, w, seed)
    assert ref.valid(H, s, e, w)
    path = os.path.join(outdir, "plant_%s.txt" % tag)
    ref.write_challenge(path, H, s, w, seed)
    return H, s, e, path


# ---------------------------------------------------------------- A
def check_rounds(outdir, quick):
    cases = [("n40 w6 b2 a3 l5 J4", 20, 6, 2, 3, 5, 4), ("n40 w6 b1 a2 l4 J2", 20, 6, 1, 2, 4, 2),
             ("n40 w6 b2 a4 l8 J6", 20, 6, 2, 4, 8, 6), ("n40 w6 b3 a6 l10 J3", 20, 6, 3, 6, 10, 3),
             ("n64 w8 b2 a5 l8 J4", 32, 8, 2, 5, 8, 4), ("n64 w8 b3 a8 l12 J3", 32, 8, 3, 8, 12, 3)]
    if not quick:
        cases += [("n96 w10 b2 a8 l10 J4", 48, 10, 2, 8, 10, 4), ("n96 w10 b3 a10 l16 J4", 48, 10, 3, 10, 16, 4)]
    for name, m, w, b, a, lam, J in cases:
        H, s, e = ref.plant(m, w, 11)
        path = os.path.join(outdir, "chk_%s.txt" % name.split()[0].replace(" ", "_"))
        ref.write_challenge(path, H, s, w, 11)
        n = 2 * m
        prm = G.Params(n, w, b, a, lam, J, candcap=400000)
        g = gpu(H, s, w, prm, 1)
        rounds = 2 if quick else 3
        ok = True
        tot = {"coll": 0, "pass": 0, "T1": 0}
        for rnd in range(rounds):
            g.out.fill(0)
            g.launch(seed=((rnd + 3) << 32) | 1, max_rounds=1, mode=1, seconds=120.0)
            d = G.read_dump(g.out.get(), g)
            if d["M"] != m or d["npiv"] != m or d["stopped"] != 0:
                ok = False
                continue
            try:
                Qr, spr = ref.systematic(H, s, d["piv"], d["out"])
            except ValueError:
                ok = False
                continue
            ok &= sorted(d["piv"] + d["out"]) == list(range(n)) and np.array_equal(d["Q"], Qr) and np.array_equal(d["sp"], spr)
            r = ref.run_round(Qr, spr, w, b, d["ra"], d["alpha"], d["projs"])
            ok &= (sorted(d["T1"]) == sorted(r["T1"])) and (sorted(d["T2"]) == sorted(r["T2"]))
            ok &= d["ncand"] <= prm.candcap and d["badq"] == 0
            rc = set((j, r["T1"][i1], r["T2"][i2]) for j, i1, i2 in r["collisions"])
            rcp = set((j, r["T1"][i1], r["T2"][i2]) for j, i1, i2, _x, _y in r["solutions"])
            ok &= (d["coll"] == rc) and (d["passing"] == rcp)
            for j, i1, i2, x, y in r["solutions"]:
                ev = ref.error_vector(Qr, spr, d["ra"], x, y, d["piv"], d["out"])
                ok &= ref.valid(H, s, ev, w)
            tot["coll"] += len(rc)
            tot["pass"] += len(rcp)
            tot["T1"] += len(d["T1"])
        record("A  round vs reference: " + name, ok, "%d rounds, collisions %d, passing %d, |T1| %d%s" % (
            rounds, tot["coll"], tot["pass"], tot["T1"], "" if not FAST else " (joins by sorted buckets)"))


# ---------------------------------------------------------------- B
def elimination_check(outdir):
    for m, w in ((20, 6), (64, 16), (147, 36), (295, 72)):
        H, s, e = ref.plant(m, w, 7)
        n = 2 * m
        prm = G.Params(n, w, 2, 6 if m < 100 else 14, 8, 2)
        nblk = G.sm_count()
        g = gpu(H, s, w, prm, nblk)
        g.reset()
        t0 = time.time()
        while time.time() - t0 < 3.0:
            g.launch(seed=5, max_rounds=(1 << 31) - 1, mode=2, seconds=0.3)
        st = g.stats()
        record("B  elimination self-check n=%d" % n, st["badpiv"] == 0 and st["chk"] > 100 and st["rank"] == 0,
               "%d rounds, %d words wrong, %d rank failures" % (st["chk"], st["badpiv"], st["rank"]))


# ---------------------------------------------------------------- C
def solves(outdir, quick):
    cases = [("n40 w6", 20, 6, 2, 3, 5, 4, 3), ("n64 w8", 32, 8, 2, 6, 9, 4, 3), ("n96 w10", 48, 10, 3, 10, 16, 4, 2)]
    for name, m, w, b, a, lam, J, seeds in cases:
        n = 2 * m
        prm = G.Params(n, w, b, a, lam, J)
        r = model.analyse(n, m, w, b, a, lam, J)
        fh = model.fixed_hit(n, m, w, b, a, lam, J)
        nblk = G.sm_count()
        rounds, good, same = [], 0, 0
        t_all = 0.0
        for seed in range(1, (2 if quick else seeds) + 1):
            H, s, e = ref.plant(m, w, 100 + seed)
            g = gpu(H, s, w, prm, nblk)
            t0 = time.time()
            k = 0
            found = None
            while found is None and time.time() - t0 < 120:
                g.res.fill(0)
                g.stop.fill(0)
                g.launch(seed=seed + 7919 * k, max_rounds=(1 << 31) - 1, mode=0, seconds=0.5)
                k += 1
                rr = g.res.get().reshape(nblk, -1)
                hit = np.nonzero(rr[:, 0])[0]
                if len(hit):
                    found = G.unpack(rr[hit[0], 2:], n)
            t_all += time.time() - t0
            if found is None:
                continue
            rounds.append(g.stats()["use"])
            good += ref.valid(H, s, found, w)
            same += np.array_equal(found, e)
        ok = good == len(rounds) == (2 if quick else seeds) and len(rounds) > 0
        record("C  solve planted instances: " + name, ok,
               "%d solves, %d valid, %d identical to the planted error, rounds used %s, model 1/p_lo = 2^%.1f, "
               "1/(fixed-solution rate) = 2^%.1f, %.1f s" % (len(rounds), good, same, rounds, r["neg_log2_p"], -math.log2(fh), t_all))


# ---------------------------------------------------------------- D
def statistics(outdir, quick):
    cases = [("n40 w6", 20, 6, 2, 3, 5, 4), ("n40 w6", 20, 6, 2, 4, 8, 6), ("n64 w8", 32, 8, 2, 6, 9, 4),
             ("n64 w8", 32, 8, 3, 10, 14, 3)]
    seconds = 3.0 if quick else 6.0
    for name, m, w, b, a, lam, J in cases:
        n = 2 * m
        prm = G.Params(n, w, b, a, lam, J, dcap=256, dsrep=256)
        r = model.analyse(n, m, w, b, a, lam, J)
        fh = model.fixed_hit(n, m, w, b, a, lam, J)
        H, s, e = ref.plant(m, w, 55)
        nblk = G.sm_count()
        g = gpu(H, s, w, prm, nblk)
        g.reset()
        t0 = time.time()
        k = 0
        while time.time() - t0 < seconds:
            g.launch(seed=17 + 104729 * k, max_rounds=(1 << 31) - 1, mode=3, seconds=0.3, flags=64, target=e)
            k += 1
        st = g.stats()
        use = max(st["use"], 1)
        reps = g.reported()
        good = sum(1 for ev, _r, _b in reps if ref.valid(H, s, ev, w))
        same = sum(1 for ev, _r, _b in reps if np.array_equal(ev, e))
        e_lo, p_lo = r["E_lo"], r["p_lo"]
        meas_e, meas_p = st["dist"] / use, st["rs"] / use
        meas_t = st["rt"] / use
        # binomial standard errors
        se_p = math.sqrt(max(st["rs"], 1)) / use
        se_t = math.sqrt(max(st["rt"], 1)) / use
        # E_lo is the model's number of distinct solutions hit per round, for a uniformly random window, Q rows
        # and projections; the kernel draws them with keyed permutations, so half of it is required here.  The
        # planted error's rate is compared with the model's formula for one fixed solution
        ok = (good == len(reps)) and (st["badq"] == 0) and (st["ovf"] == 0)             and (meas_e + 5 * math.sqrt(meas_e / use) >= 0.5 * e_lo)             and (0.5 * fh <= meas_t + 4 * se_t) and (meas_t <= 2.0 * fh + 4 * se_t)
        record("D  statistics: " + name + " b%d a%d l%d J%d" % (b, a, lam, J), ok,
               "rounds %d; rounds with a solution %.3e (model lower bound %.3e, ratio %.2f); distinct solutions per round "
               "%.3e (lower bound %.3e, ratio %.2f); planted error found in %.3e of rounds (model %.3e, ratio %.2f), "
               "%.3f hits with multiplicity per such round; reported %d, %d valid, %d the planted error; failed Q checks %d, rounds with a full solution table %d" % (
                   use, meas_p, p_lo, (meas_p / p_lo if p_lo > 0 else float("nan")), meas_e, e_lo, meas_e / e_lo, meas_t, fh, meas_t / fh,
                   st["tgt"] / max(st["rt"], 1), len(reps), good, same, st["badq"], st["ovf"]))


# ---------------------------------------------------------------- E
def forced(outdir, quick):
    cases = [("n40 w6", 20, 6, 2, 3, 5, 4), ("n64 w8", 32, 8, 3, 8, 12, 3), ("n96 w10", 48, 10, 3, 10, 16, 4)]
    for name, m, w, b, a, lam, J in cases:
        n = 2 * m
        H, s, e = ref.plant(m, w, 77)
        prm = G.Params(n, w, b, a, lam, J, dsrep=64)
        nblk = G.sm_count()
        g = gpu(H, s, w, prm, nblk)
        sup = np.nonzero(e)[0]
        rest = np.nonzero(1 - e)[0]
        rng = np.random.default_rng(5)
        perm = np.stack([G.forced_permutation(sup, rest, prm, rng) for _ in range(nblk)])
        g.reset()
        rounds = 2 if quick else 5
        for k in range(rounds):
            g.launch(seed=(k << 32) | 1, max_rounds=1, mode=5, seconds=120.0, perm=perm, flags=1 + 4 + 64 + 128, target=e)
        st = g.stats()
        reps = g.reported()
        good = sum(1 for ev, _r, _b in reps if ref.valid(H, s, ev, w))
        same = sum(1 for ev, _r, _b in reps if np.array_equal(ev, e))
        t_res = int(len(sup)) - 2 * b
        mm = m - a
        q = math.comb(mm - t_res, lam) / math.comb(mm, lam)
        # ordered representations of the target's window vector, and how many pass the forced alpha
        reps_all = model.representations(prm.h0, b, b) * model.representations(prm.h1, b, b)
        passing = 1.0 + (reps_all - 1) / 2 ** a
        expected = passing * (1 + (J - 1) * q)
        hits = st["tgt"] / max(st["use"], 1)
        ok = (st["use"] == rounds * nblk) and (st["rt"] == st["use"]) and (good == len(reps)) and (st["badq"] == 0)             and (st["ovf"] == 0) and same > 0 and hits >= 1.0
        record("E  forced rounds: " + name + " b%d" % b, ok,
               "%d prescribed rounds, planted error found in %d; %.1f target hits per round (expected about %.1f: %.0f of %d ordered "
               "representations pass alpha, %.2f projections capture each); reported %d, %d valid, %d the planted error" % (
                   st["use"], st["rt"], hits, expected, passing, reps_all, 1 + (J - 1) * q, len(reps), good, same))


# ---------------------------------------------------------------- F, G (full size)
def full_forced(a):
    """prescribed rounds on a planted instance of any size, at the given parameters: every block must find the
    planted error, and every solution the kernel reports must satisfy H e = s"""
    H, s, w = ref.read_challenge(a.full_planted)
    n = H.shape[1]
    truth = G.read_truth(a.truth, n)
    if not ref.valid(H, s, truth, w):
        raise ValueError("the truth file is not a solution of the instance")
    prm = G.Params(n, w, a.fb, a.fa, a.flam, a.fj, dsrep=64)
    g = gpu(H, s, w, prm, G.sm_count())
    nblk = g.nblk
    sup, rest = np.nonzero(truth)[0], np.nonzero(1 - truth)[0]
    rng = np.random.default_rng(5)
    perm = np.stack([G.forced_permutation(sup, rest, prm, rng) for _ in range(nblk)])
    g.reset()
    t0 = time.time()
    for k in range(a.frounds):
        g.launch(seed=(k << 32) | 1, max_rounds=1, mode=5, seconds=300.0, perm=perm, flags=1 + 4 + 64 + 128, target=truth)
    el = time.time() - t0
    st = g.stats()
    reps = g.reported()
    good = sum(1 for ev, _r, _b in reps if ref.valid(H, s, ev, w))
    same = sum(1 for ev, _r, _b in reps if np.array_equal(ev, truth))
    hits = st["tgt"] / max(st["use"], 1)
    ok = (st["use"] == a.frounds * nblk) and (st["rt"] == st["use"]) and (good == len(reps)) and (st["badq"] == 0) \
        and (st["ovf"] == 0) and same > 0 and hits >= 1.0
    record("F  full-size forced rounds: " + os.path.basename(a.full_planted), ok,
           "n=%d w=%d, (b,a,lam,J)=(%d,%d,%d,%d), %d blocks, device memory %.2f GB; %d prescribed rounds in %.1f s, planted error found in %d; "
           "%.2f target hits per round; reported %d, %d valid, %d the planted error; failed Q checks %d" % (
               n, w, a.fb, a.fa, a.flam, a.fj, nblk, g.byt / 2 ** 30, st["use"], el, st["rt"], hits, len(reps), good, same, st["badq"]))


def full_throughput(a):
    """whole rounds on an instance file, without stopping: how fast one card runs the document's round, and
    whether anything is reported that is not a solution"""
    H, s, w = ref.read_challenge(a.full_instance)
    n = H.shape[1]
    prm = G.Params(n, w, a.fb, a.fa, a.flam, a.fj, dcap=64, dsrep=64)
    g = gpu(H, s, w, prm, G.sm_count())
    r = model.analyse(n, n // 2, w, a.fb, a.fa, a.flam, a.fj)
    g.reset()
    t0 = time.time()
    k = 0
    while time.time() - t0 < a.fseconds:
        g.launch(seed=17 + 104729 * k, max_rounds=(1 << 31) - 1, mode=3, seconds=0.5)
        k += 1
    el = time.time() - t0
    st = g.stats()
    use = max(st["use"], 1)
    reps = g.reported()
    good = sum(1 for ev, _r, _b in reps if ref.valid(H, s, ev, w))
    ok = (good == len(reps)) and (st["badq"] == 0) and (st["rank"] == 0) and (st["abort"] == 0) and use > 100
    cyc = max(st["cycles"], 1)
    record("G  full-size rounds: " + os.path.basename(a.full_instance), ok,
           "n=%d w=%d, (b,a,lam,J)=(%d,%d,%d,%d), %d blocks, device memory %.2f GB; %d rounds in %.1f s = %.0f rounds/s per card; "
           "rank failures %d, aborts %d, failed Q checks %d; |T1| %.0f per round (model %.0f), collisions per round %.0f (model %.0f); "
           "solutions passing all checks %d, reported %d, %d valid; model: one solve per 2^%.2f rounds; %.0f us per round per block "
           "(elimination %.0f%%, lists %.0f%%, projections %.0f%%); modelled 2^%.2f bit operations per round" % (
               n, w, a.fb, a.fa, a.flam, a.fj, g.nblk, g.byt / 2 ** 30, st["use"], el, st["use"] / el, st["rank"], st["abort"], st["badq"],
               st["sumT1"] / use, prm.L, st["coll"] / use, prm.J * r["collisions"], st["hit"], len(reps), good, r["neg_log2_p"],
               1e6 * cyc / g.ticks / use, 100 * st["elim"] / cyc, 100 * (st["ins"] + st["lst"]) / cyc, 100 * st["prj"] / cyc, r["log2_cost"]))


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--quick", action="store_true")
    ap.add_argument("--out", default=os.path.join(HERE, "test", "out_validate"))
    ap.add_argument("--only", default="ABCDEFG")
    ap.add_argument("--fast", action="store_true", help="joins by sorted buckets (sd590_fast.cu)")
    ap.add_argument("--full-planted", default=None, help="planted instance file for check F")
    ap.add_argument("--truth", default=None, help="its planted error, one digit per column")
    ap.add_argument("--full-instance", default=None, help="instance file for check G (any solution of it would be reported)")
    ap.add_argument("--fb", type=int, default=3)
    ap.add_argument("--fa", type=int, default=21)
    ap.add_argument("--flam", type=int, default=17)
    ap.add_argument("--fj", type=int, default=24)
    ap.add_argument("--frounds", type=int, default=5)
    ap.add_argument("--fseconds", type=float, default=10.0)
    a = ap.parse_args()
    if a.fast:
        G.FAST = True
        globals()["FAST"] = True
    os.makedirs(a.out, exist_ok=True)
    import cupy as cp
    print("device: %s, %d stream processors; kernel: %s" % (
        cp.cuda.runtime.getDeviceProperties(0)["name"].decode(), G.sm_count(), "sorted buckets" if FAST else "hash tables"), flush=True)
    if "A" in a.only:
        check_rounds(a.out, a.quick)
    if "B" in a.only:
        elimination_check(a.out)
    if "C" in a.only:
        solves(a.out, a.quick)
    if "D" in a.only:
        statistics(a.out, a.quick)
    if "E" in a.only:
        forced(a.out, a.quick)
    if "F" in a.only and a.full_planted and a.truth:
        full_forced(a)
    if "G" in a.only and a.full_instance:
        full_throughput(a)
    bad = [n for n, ok in RESULTS if not ok]
    print("SUMMARY: %d checks, %d failed %s" % (len(RESULTS), len(bad), bad if bad else ""))
    print("RESULT:", "PASS" if not bad else "FAIL")


if __name__ == "__main__":
    main()
