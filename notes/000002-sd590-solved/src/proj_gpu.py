#!/usr/bin/env python3
"""proj_gpu.py -- host program for sd590_dev.cu: two-level information-set decoding with random projections.

usage:
  proj_gpu.py plant   --m M --w W --seed N <instance> <truth>        a planted instance in the challenge format
  proj_gpu.py check   <instance> [--rounds K] [--b --a --lam --j]    rounds of block 0 against the numpy reference
  proj_gpu.py solve   <instance> <outdir> [--seed N] [--b --a --lam --j] [--max-sec S]
  proj_gpu.py stat    <instance> [--truth <file>] [--max-sec S] ...  count solutions per round, against the model
  proj_gpu.py bench   <instance> [--max-sec S] ...                   elimination check and time per round
  proj_gpu.py forced  <instance> --truth <file> [--rounds K] ...     prescribed rounds that must find the target
  proj_gpu.py best    --n N --w W [--b 2 3]                          parameters of the smallest modelled cost
"""
import argparse
import hashlib
import json
import math
import os
import socket
import sys
import time

import numpy as np

HERE = os.path.dirname(os.path.abspath(__file__))
FAST = os.environ.get("PROJ_FAST") == "1"     # joins by sorted buckets (sd590_fast.cu) instead of hash tables
sys.path.insert(0, HERE)
import proj_model as model      # noqa: E402
import proj_ref as ref           # noqa: E402


# ---------------------------------------------------------------- parameters
def volume(h, b):
    return sum(math.comb(h, j) for j in range(min(h, b) + 1))


class Params:
    def __init__(self, n, w, b, a, lam, J, ltc=None, dcap=64, dsrep=512, candcap=200000):
        if n % 2:
            raise ValueError("the kernel needs n = 2M")
        M = n // 2
        if not (1 <= b <= 3 and 1 <= a <= 24 and 1 <= lam <= 24 and J >= 1):
            raise ValueError("need 1 <= b <= 3, 1 <= a <= 24, 1 <= lam <= 24, J >= 1")
        if M + a > 1024 or M - a < lam:
            raise ValueError("need M + a <= 1024 and M - a >= lam")
        self.n, self.w, self.b, self.a, self.lam, self.J = n, w, b, a, lam, J
        self.M = M
        self.NW = (M + 63) // 64
        self.WIN = M + a
        self.XW = (self.WIN + 63) // 64
        self.RW = 1 + self.XW + self.NW
        self.h0, self.h1 = self.WIN // 2, self.WIN - self.WIN // 2
        self.A, self.B = volume(self.h0, b), volume(self.h1, b)
        self.L = self.A * self.B // 2 ** a
        if ltc is None:
            ltc = min(2 ** 24, max(64, int(1.5 * self.L) + 65536))     # the list sizes fluctuate by about sqrt(L) only
        self.ltc = ltc
        self.tbl = max(8, (2 * self.A).bit_length())              # 2^tbl >= 2 A
        self.tbj = max(8, (2 * max(self.L, 1)).bit_length())         # 2^tbj >= 2 L
        self.dcap, self.dsrep, self.candcap = dcap, dsrep, candcap
        if self.ltc > 2 ** 24:
            raise ValueError("LTC must be at most 2^24")

    def text(self):
        return "n=%d w=%d b=%d a=%d lam=%d J=%d: A=%d B=%d, L=%d, LTC=%d, tables 2^%d and 2^%d" % (
            self.n, self.w, self.b, self.a, self.lam, self.J, self.A, self.B, self.L, self.ltc, self.tbl, self.tbj)


def best(n, w, bs=(1, 2, 3), mem_gib=None, verbose=True):
    """the parameters with the smallest modelled bit-operation count (model of the document)"""
    out = None
    for b in bs:
        for a in range(1, min(24, n // 2 - 1)):
            for lam in range(1, 25):
                if n // 2 - a < lam:
                    continue
                for J in range(1, 65):
                    try:
                        r = model.analyse(n, n // 2, w, b, a, lam, J)
                    except ValueError:
                        continue
                    if mem_gib is not None and r["memory_mib"] > mem_gib * 1024:
                        continue
                    if out is None or r["log2_time"] < out[0]["log2_time"]:
                        out = (r, (b, a, lam, J))
    if verbose and out:
        r, p = out
        print("model optimum: (b, a, lam, J) = %s, 2^%.2f bit operations, memory %.2f MiB, 1/p_lo = 2^%.2f rounds" % (
            p, r["log2_time"], r["memory_mib"], r["neg_log2_p"]))
    return out


# ---------------------------------------------------------------- bit packing
def pack(rows):
    """(k, L) bits -> (k, ceil(L/64)) uint64 words, bit i of a word = position 64 * wd + i"""
    rows = np.asarray(rows, dtype=np.uint8)
    k, L = rows.shape
    NW = (L + 63) // 64
    padded = np.zeros((k, NW * 64), dtype=np.uint8)
    padded[:, :L] = rows
    return np.ascontiguousarray(np.packbits(padded, axis=1, bitorder="little")).view(np.uint64).reshape(k, NW)


def unpack(words, L):
    out = np.zeros(len(words) * 64, dtype=np.uint8)
    for wd, x in enumerate(words):
        v = int(x)
        for i in range(64):
            out[wd * 64 + i] = (v >> i) & 1
    return out[:L]


def read_truth(path, n):
    with open(path, "r", encoding="ascii") as f:
        tr = np.array([int(c) for c in f.read().strip()], dtype=np.uint8)
    if len(tr) != n:
        raise ValueError("the truth file has not the length of the instance")
    return tr


# ---------------------------------------------------------------- the device
class Gpu:
    def __init__(self, H, s, w, prm, nblk, nt=1024, fast=False):
        import cupy as cp
        self.cp = cp
        self.prm = prm
        self.fast = bool(fast)
        self.esize = 1 if self.fast else prm.RW      # words per list element in the dump
        self.csize = 4 if self.fast else 3         # words per dumped collision
        n, M = prm.n, prm.M
        P = {"N": n, "W": w, "BW": prm.b, "A1": prm.a, "LAM": prm.lam, "NPJ": prm.J, "NT": nt, "TBL": prm.tbl,
             "TBJ": prm.tbj, "LTC": prm.ltc, "DCAP": prm.dcap, "DSREP": prm.dsrep, "CANDCAP": prm.candcap,
             "PB": max(1, (n - 1).bit_length()), "PRB": max(1, (M - 1).bit_length())}
        self.P = P
        self.dC = 16 + 2 * M + M * prm.NW + prm.NW + prm.a + prm.J * prm.lam + 8 + 2 * prm.ltc * self.esize
        self.NB = 1 << min(prm.a, 19)              # buckets of the first join
        if self.fast:
            # regions of a projection: about 1200 list elements each, so that a region fits in shared memory
            rbits = max(min(prm.lam, 6), max((prm.L + int(os.environ.get("PROJ_REGTARGET") or 900) - 1) // int(os.environ.get("PROJ_REGTARGET") or 900), 1).bit_length())
            if prm.lam - rbits > 12 or rbits > prm.lam:
                raise ValueError("with the fast kernel lam must be at most RBITS + 12 (choose a smaller a)")
            mean = prm.L / 2 ** rbits
            cap = max(64, int(mean + 6 * math.sqrt(mean) + 128))
            cap = min((cap + 3) & ~3, 2048, nt)  # one element of a region per thread; a multiple of four
            P["RBITS"], P["CAP"] = rbits, cap
            self.reg2, self.cap = 2 ** rbits, cap
        src = os.environ.get("PROJ_SRC") or ("sd590_fast.cu" if self.fast else "sd590_dev.cu")     # experiments name another file
        if not os.path.isabs(src):
            src = os.path.join(HERE, src)
        with open(src, "r", encoding="utf-8") as f:
            src = f.read()
        opts = ["-std=c++17"] + ["-D%s=%d" % (k, v) for k, v in P.items()]
        if os.environ.get("PROJ_TIMERSPLIT"):
            opts.append("-DTIMERSPLIT")
        if os.environ.get("PROJ_STAGE"):
            opts.append("-DSTAGE=1")
        if os.environ.get("PROJ_CUT"):
            opts.append("-DCUTAT=" + os.environ["PROJ_CUT"])
        if os.environ.get("PROJ_DBGBLK"):
            opts.append("-DDBGBLK=" + os.environ["PROJ_DBGBLK"])
        if os.environ.get("PROJ_FILTERALL"):
            opts.append("-DFILTERALL=1")
        for o in (os.environ.get("PROJ_DBGOPTS") or "").split():
            opts.append(o)
        self.mod = cp.RawModule(code=src, options=tuple(opts))
        self.ker = self.mod.get_function("proj_kernel")
        self.dyn = ((4 * ((M + 3) & ~3) * 12 + (8 if (M * prm.NW) & 1 else 0)) if self.fast else 0) + 8 * prm.NW * (M + (M if not self.fast else 0) + 16) + (65536 if self.fast else 0)
        self.ker.max_dynamic_shared_size_bytes = self.dyn
        self.HC = cp.asarray(pack(H.T).reshape(-1))
        self.S = cp.asarray(pack(s[None, :])[0])
        NWN = (n + 63) // 64
        self.NWN = NWN
        def need_of(nb):
            w64 = nb * ((2 * prm.ltc + 2 * self.reg2 * self.cap + prm.A + prm.B if self.fast
                         else (1 << prm.tbl) + (1 << prm.tbj) + 2 * prm.ltc * prm.RW)
                        + prm.dcap * prm.RW + prm.dsrep * (NWN + 1))
            return w64 * 8 + (self.dC + self.csize * prm.candcap + 16) * 8

        free, total = cp.cuda.runtime.memGetInfo()
        need = need_of(nblk)
        while nblk > 1 and need > free - (1 << 27):            # fewer blocks in parallel when the card is small
            nblk -= 1
            need = need_of(nblk)
        self.nblk = nblk
        self.P["NT"] = nt
        if need > free - (1 << 27):
            raise MemoryError("the buffers of one block need %.2f GB, the card has %.2f GB free" % (need / 2 ** 30, free / 2 ** 30))
        self.byt = need
        if self.fast:
            self.basev = cp.zeros(nblk * (prm.A + prm.B), dtype=cp.uint64)
            self.T1s = cp.zeros(nblk * 2 * self.reg2 * self.cap, dtype=cp.uint64)
        else:
            self.tabL = cp.zeros(nblk * (1 << prm.tbl), dtype=cp.uint64)
            self.tabJ = cp.zeros(nblk * (1 << prm.tbj), dtype=cp.uint64)
        self.T1 = cp.zeros(nblk * prm.ltc * self.esize, dtype=cp.uint64)
        self.T2 = cp.zeros(nblk * prm.ltc * self.esize, dtype=cp.uint64)
        self.ds = cp.zeros(nblk * prm.dcap * prm.RW, dtype=cp.uint64)
        self.rep = cp.zeros(nblk * prm.dsrep * (NWN + 1), dtype=cp.uint64)
        self.res = cp.zeros(nblk * (2 + NWN), dtype=cp.uint64)
        self.st = cp.zeros(nblk * 16, dtype=cp.uint32)
        self.stop = cp.zeros(1, dtype=cp.uint32)
        self.prof = cp.zeros(nblk * 16, dtype=cp.uint64)
        self.out = cp.zeros(self.dC + self.csize * prm.candcap + 16, dtype=cp.uint64)
        self.stream = cp.cuda.Stream(non_blocking=True)
        self.ticks = cp.cuda.runtime.deviceGetAttribute(13, 0) * 1000.0     # clock rate in Hz
        self.gperm = cp.zeros(nblk * n, dtype=cp.uint32)
        self.gin = cp.zeros(4 + prm.a + prm.J * prm.lam, dtype=cp.uint32)
        self.gtarget = cp.zeros(NWN, dtype=cp.uint64)
        self.dbg_words = 4096                                   # per block: [0] stage, [1..] per-thread marks
        self.dbg_host = cp.cuda.alloc_pinned_memory(nblk * 8 * self.dbg_words)   # readable while the kernel runs
        self.dbg_ptr = self.dbg_host.ptr                      # unified addressing: the host pointer is device addressable
        np.frombuffer(self.dbg_host, dtype=np.uint64)[:] = 0

    def launch(self, seed, max_rounds, mode, seconds=0.35, perm=None, flags=0, alpha=None, ra=None, proj=None, target=None):
        """perm: (nblk, n) column orders; ra: the a Q rows; proj: rows of the projections (J * lam, or lam)"""
        cp, prm = self.cp, self.prm
        u64, u32, i64, i32 = np.uint64, np.uint32, np.int64, np.int32
        gin = np.zeros(4 + prm.a + prm.J * prm.lam, dtype=np.uint32)
        gin[0] = flags
        gin[1] = 0 if alpha is None else int(alpha)
        pos = 2 + prm.a
        if ra is not None:
            gin[2:2 + prm.a] = np.asarray(ra, dtype=np.uint32)
        if proj is not None:
            p = np.asarray(proj, dtype=np.uint32).reshape(-1)
            gin[pos:pos + len(p)] = p
        self.gin[:len(gin)] = cp.asarray(gin)
        if perm is not None:
            self.gperm[:] = cp.asarray(np.asarray(perm, dtype=np.uint32).reshape(-1))
        if target is not None:
            self.gtarget[:] = cp.asarray(pack(np.asarray(target, dtype=np.uint8)[None, :])[0])
        if self.fast:
            buffers = (self.basev.data.ptr, self.basev.data.ptr, self.T1.data.ptr, self.T2.data.ptr, self.T1s.data.ptr,
                       self.ds.data.ptr, self.rep.data.ptr)
        else:
            buffers = (self.tabL.data.ptr, self.tabJ.data.ptr, self.T1.data.ptr, self.T2.data.ptr, self.ds.data.ptr, self.rep.data.ptr)
        args = (self.HC.data.ptr, self.S.data.ptr) + buffers + ( self.res.data.ptr, self.st.data.ptr, self.stop.data.ptr,
                self.prof.data.ptr, self.out.data.ptr, self.gperm.data.ptr, self.gin.data.ptr, self.gtarget.data.ptr,
                u64(seed & ((1 << 64) - 1)), u32(max_rounds), i64(int(seconds * self.ticks)), i32(mode),
                u64(self.dbg_ptr))
        cp.cuda.runtime.deviceSynchronize()        # the inputs were prepared on another stream
        with self.stream:
            self.ker((self.nblk,), (self.P["NT"],), args, shared_mem=self.dyn, stream=self.stream)
            self.stream.synchronize()

    def stats(self):
        st = self.st.get().reshape(self.nblk, 16)
        pf = self.prof.get().reshape(self.nblk, 16)
        return {"round": int(st[:, 0].min()), "att": int(st[:, 1].sum()), "use": int(st[:, 2].sum()),
                "rank": int(st[:, 3].sum()), "abort": int(st[:, 4].sum()), "rs": int(st[:, 5].sum()), "rt": int(st[:, 6].sum()),
                "ovf": int(st[:, 9].sum()),
                "badpiv": int(st[:, 7].sum()), "chk": int(st[:, 8].sum()),
                "cycles": int(pf[:, 0].sum()), "elim": int(pf[:, 1].sum()), "prep": int(pf[:, 2].sum()),
                "ins": int(pf[:, 3].sum()), "lst": int(pf[:, 4].sum()), "prj": int(pf[:, 5].sum()),
                "dist": int(pf[:, 6].sum()), "hit": int(pf[:, 7].sum()), "tgt": int(pf[:, 8].sum()),
                "coll": int(pf[:, 9].sum()), "sumT1": int(pf[:, 10].sum()), "sumT2": int(pf[:, 11].sum()),
                "rep": int(pf[:, 12].sum()), "badq": int(pf[:, 13].sum()), "stage": int(pf[:, 14].max())}

    def reported(self):
        """the solutions the kernel reported, in original coordinates, with (round, block)"""
        r = self.rep.get().reshape(self.nblk, self.prm.dsrep, self.NWN + 1)
        out = []
        for b in range(self.nblk):
            for i in range(self.prm.dsrep):
                if r[b, i, self.NWN] != 0 or r[b, i, :self.NWN].any():
                    tag = int(r[b, i, self.NWN])       # a Python int: bit operations with numpy 1 need it
                    out.append((unpack(r[b, i, :self.NWN], self.prm.n), tag & 0xFFFFFFFF, tag >> 32))
        return out

    def reset(self):
        self.st.fill(0)
        self.prof.fill(0)
        self.rep.fill(0)


def sm_count():
    import cupy as cp
    return int(cp.cuda.runtime.deviceGetAttribute(16, 0))


def model_line(n, w, prm):
    r = model.analyse(n, n // 2, w, prm.b, prm.a, prm.lam, prm.J)
    return r


# ---------------------------------------------------------------- modes
def mode_plant(a):
    H, s, e = ref.plant(a.m, a.w, a.seed)
    if not ref.valid(H, s, e, a.w):
        raise AssertionError("the planted instance is wrong")
    ref.write_challenge(a.paths[0], H, s, a.w, a.seed)
    with open(a.paths[1], "w", newline="\n") as f:
        f.write("".join(map(str, e.tolist())) + "\n")
    print("written %s (n=%d, w=%d, seed %d) and %s" % (a.paths[0], 2 * a.m, a.w, a.seed, a.paths[1]))


def unpack_support(ps, width=10, off=0):
    sz = ps & 3
    return tuple(off + ((ps >> (2 + width * t)) & ((1 << width) - 1)) for t in range(sz))


def element(word, width=10, off=0):
    """a list element as the numpy reference names it: (left support, right support); positions of the right
    support are counted from `off` when they take `width` bits"""
    w = int(word)
    return unpack_support(w & 0xFFFFFFFF, width), unpack_support(w >> 32, width, off)


def read_dump(o, g):
    """the round that block 0 dumped in mode 1: its systematic form, its random choices, its lists, its collisions"""
    prm = g.prm
    M, NW, ES, CS = prm.M, prm.NW, g.esize, g.csize
    dPiv, dOut, dQ, dS = 16, 16 + M, 16 + 2 * M, 16 + 2 * M + M * NW
    dRa = dS + NW
    dPr = dRa + prm.a
    dT1 = dPr + prm.J * prm.lam + 8
    dT2 = dT1 + prm.ltc * ES
    dC = dT2 + prm.ltc * ES
    o = [int(v) for v in o]                    # Python ints: bit operations with numpy 1 need them
    n1, n2 = o[5], o[6]
    ew = 8 if g.fast else 10                   # bits per position in the packed supports of the kernel
    ew, h0 = (8, (M + prm.a) // 2) if g.fast else (10, 0)   # bits per position in the packed supports of the kernel
    T1 = [element(o[dT1 + i * ES], ew, h0) for i in range(n1)]
    T2 = [element(o[dT2 + i * ES], ew, h0) for i in range(n2)]
    coll, passing = set(), set()
    for c in range(min(int(o[8]), prm.candcap)):
        if g.fast:
            e1, e2, j, ok = element(o[dC + CS * c], ew, h0), element(o[dC + CS * c + 1], ew, h0), int(o[dC + CS * c + 2]), o[dC + CS * c + 3]
        else:
            i1, i2, j, ok = o[dC + CS * c] & 0xFFFFFFFF, o[dC + CS * c] >> 32, o[dC + CS * c + 1], o[dC + CS * c + 2]
            e1, e2 = T1[i1], T2[i2]
        coll.add((j, e1, e2))
        if ok:
            passing.add((j, e1, e2))
    q = o[dQ:dQ + M * NW]                      # the systematic form, word by word
    return {"M": int(o[0]), "round": int(o[1]), "piv": [int(o[dPiv + r]) for r in range(M)],
            "out": [int(o[dOut + i]) for i in range(M)], "alpha": int(o[7]),
            "Q": np.array([[(q[i * NW + r // 64] >> (r % 64)) & 1 for i in range(M)] for r in range(M)], dtype=np.uint8),
            "sp": unpack(np.array(o[dS:dS + NW], dtype=np.uint64), M), "ra": o[dRa:dRa + prm.a],
            "projs": [[o[dPr + j * prm.lam + i] for i in range(prm.lam)] for j in range(prm.J)],
            "T1": T1, "T2": T2, "coll": coll, "passing": passing, "ncand": o[8], "hits": o[9],
            "distinct": o[10], "target_hits": o[11], "badq": o[13], "npiv": o[14], "stopped": o[15]}


def mode_check(path, a):
    """rounds of block 0, dumped, against the numpy reference: systematic form, lists, collisions, solutions"""
    H, s, w = ref.read_challenge(path)
    n = H.shape[1]
    M = n // 2
    prm = Params(n, w, a.b, a.a, a.lam, a.j, candcap=a.candcap)
    g = Gpu(H, s, w, prm, 1, fast=(a.fast or FAST))
    print(prm.text() + ("; joins by sorted buckets" if g.fast else "; joins by hash tables"))
    truth = read_truth(a.truth, n) if a.truth else None
    ok = True
    for k in range(a.rounds):
        rnd = a.first + k
        g.out.fill(0)
        g.launch(seed=(rnd << 32) | 1, max_rounds=1, mode=1, seconds=60.0, flags=(64 if truth is not None else 0), target=truth)
        d = read_dump(g.out.get(), g)
        if d["M"] != M:
            print("round %d: no dump (rank failure?)" % rnd)
            ok = False
            continue
        if d["stopped"]:
            print("round %d: stopped early (a list was full)" % rnd)
            ok = False
            continue
        try:
            Qr, spr = ref.systematic(H, s, d["piv"], d["out"])
        except ValueError as ex:
            print("round %d: reference elimination failed: %s" % (rnd, ex))
            ok = False
            continue
        r = ref.run_round(Qr, spr, w, prm.b, d["ra"], d["alpha"], d["projs"])
        same_form = (sorted(d["piv"] + d["out"]) == list(range(n))) and np.array_equal(d["Q"], Qr) and np.array_equal(d["sp"], spr)
        same_lists = (sorted(d["T1"]) == sorted(r["T1"])) and (sorted(d["T2"]) == sorted(r["T2"]))
        rc_all = set((j, r["T1"][i1], r["T2"][i2]) for j, i1, i2 in r["collisions"])
        rc_pass = set((j, r["T1"][i1], r["T2"][i2]) for j, i1, i2, _x, _y in r["solutions"])
        same_coll = (d["coll"] == rc_all) and (d["ncand"] <= prm.candcap)
        same_pass = d["passing"] == rc_pass
        good = True
        for j, i1, i2, x, y in r["solutions"]:
            good &= ref.valid(H, s, ref.error_vector(Qr, spr, d["ra"], x, y, d["piv"], d["out"]), w)
        ok &= same_form and same_lists and same_coll and same_pass and good and d["badq"] == 0
        print("round %d: form %s, T1 %s, T2 %s (gpu %d / %d, reference %d / %d), collisions %s (gpu %d%s, reference %d), "
              "passing %s (gpu %d, reference %d), reference solutions valid %s, failed Q checks %d" % (
                  rnd, "equal" if same_form else "DIFFERENT", "equal" if sorted(d["T1"]) == sorted(r["T1"]) else "DIFFERENT",
                  "equal" if sorted(d["T2"]) == sorted(r["T2"]) else "DIFFERENT",
                  len(d["T1"]), len(d["T2"]), len(r["T1"]), len(r["T2"]),
                  "equal" if same_coll else "DIFFERENT", d["ncand"],
                  "" if d["ncand"] <= prm.candcap else " (dump truncated)", len(rc_all),
                  "equal" if same_pass else "DIFFERENT", len(d["passing"]), len(rc_pass), "yes" if good else "NO", d["badq"]), flush=True)
        if not same_lists:
            print("   only gpu in T1:", sorted(set(d["T1"]) - set(r["T1"]))[:3], " only reference in T1:", sorted(set(r["T1"]) - set(d["T1"]))[:3])
        if not same_coll:
            print("   only gpu:", sorted(d["coll"] - rc_all)[:3], " only reference:", sorted(rc_all - d["coll"])[:3])
        if truth is not None:
            print("   target hits: gpu %d" % d["target_hits"])
    print("RESULT:", "PASS" if ok else "FAIL")
    return ok


def is_target(r, x, y, ra, truth, piv, outc):
    e = ref.error_vector(r["Q"], r["sp"], ra, x, y, piv, outc) if "Q" in r else None
    return e is not None and np.array_equal(e, truth)


def mode_solve(path, outdir, a):
    H, s, w = ref.read_challenge(path)
    n = H.shape[1]
    prm = Params(n, w, a.b, a.a, a.lam, a.j)
    nblk = (a.bpm or 1) * sm_count()
    g = Gpu(H, s, w, prm, nblk, fast=(a.fast or FAST))
    r = model_line(n, w, prm)
    print(prm.text() + "; blocks=%d; device memory %.2f GB" % (nblk, g.byt / 2 ** 30))
    print("model: expected solutions per round (lower bound) %.4e -> one solve per 2^%.2f rounds; "
          "a fixed solution is found in a round with probability %.4e" % (r["p_lo"], r["neg_log2_p"], model.fixed_hit(n, n // 2, w, prm.b, prm.a, prm.lam, prm.J)), flush=True)
    if a.seed_time:                 # the seed of a real run: a time stamp, the process, the host and the card, hashed
        tag = "%d-%d-%s-%s" % (time.time_ns(), os.getpid(), socket.gethostname(), os.environ.get("PROJ_CARD", ""))
        a.seed = int(hashlib.sha256(tag.encode()).hexdigest()[:16], 16)
        print("seed %d (0x%016x), from %s" % (a.seed, a.seed, tag), flush=True)
    need = 2 ** r["neg_log2_p"]     # rounds in which a solution is expected (the model's lower bound)
    if outdir:
        os.makedirs(outdir, exist_ok=True)
    if a.status:
        os.makedirs(os.path.dirname(a.status) or ".", exist_ok=True)
    truth = read_truth(a.truth, n) if a.truth else None
    t0 = time.time()
    last = t0
    found = None
    good = False
    invalid = 0
    k = 0

    def report(elapsed, st, done):
        """the line of progress, and the status file that other programs may read"""
        rate = st["use"] / max(elapsed, 1e-9)
        print("  t=%7.1fs rounds=%d (%.0f/s) rank failures=%d aborts=%d invalid answers %d" % (
            elapsed, st["use"], rate, st["rank"], st["abort"], invalid), flush=True)
        if a.status:
            d = {"time": time.strftime("%Y-%m-%d %H:%M:%S"), "elapsed_s": elapsed, "rounds": st["use"], "attempted": st["att"],
                 "rounds_per_s": rate, "expected_rounds": need, "expected_s": need / max(rate, 1e-9),
                 "rank_failures": st["rank"], "aborts": st["abort"], "invalid_answers": invalid, "seed": a.seed,
                 "params": [prm.b, prm.a, prm.lam, prm.J], "blocks": nblk, "done": bool(done), "found": bool(good)}
            try:
                tmp = a.status + ".tmp"
                with open(tmp, "w", encoding="utf-8", newline="\n") as f:
                    json.dump(d, f, indent=1)
                os.replace(tmp, a.status)
            except OSError as e:      # the status file is for information: it must never stop the search
                print("status file not written: %s" % e, flush=True)
    while True:
        g.res.fill(0)
        g.stop.fill(0)
        g.launch(seed=a.seed + 104729 * k, max_rounds=(1 << 31) - 1, mode=0, seconds=0.5)
        k += 1
        st = g.stats()
        rr = g.res.get().reshape(nblk, -1)
        hit = np.nonzero(rr[:, 0])[0]
        now = time.time()
        if now - last >= 5.0:
            last = now
            report(now - t0, st, False)
        if len(hit):
            found = unpack(rr[hit[0], 2:], n)
            good = ref.valid(H, s, found, w)     # checked against H and s before anything else happens
            if good:
                break
            print("INVALID answer from the kernel (weight %d): the search goes on" % int(found.sum()), flush=True)
            invalid += 1
            found = None
        if a.max_sec and now - t0 >= a.max_sec:
            break
    el = time.time() - t0
    st = g.stats()
    print("rounds %d (attempted %d, rank failures %d, aborts %d, invalid answers %d), %.1f s" % (
        st["use"], st["att"], st["rank"], st["abort"], invalid, el))
    if found is None:
        print("NOT FOUND")
        report(el, st, True)
        return False
    print("answer: weight %d, syndrome check OK" % int(found.sum()))
    if truth is not None:
        print("identical to the planted error: %s" % np.array_equal(truth, found))
    if outdir:
        name = os.path.join(outdir, "answer_%s_%d.txt" % (os.path.basename(path).replace(".", "_"), a.seed))
        with open(name, "w", newline="\n") as f:
            f.write("".join(map(str, found.tolist())) + "\n")
        print("written to %s" % name)
    report(el, st, True)
    return good


def mode_stat(path, a):
    """run without stopping; count distinct solutions per round and compare with the model"""
    H, s, w = ref.read_challenge(path)
    n = H.shape[1]
    prm = Params(n, w, a.b, a.a, a.lam, a.j, dcap=a.dcap, dsrep=a.dsrep)
    nblk = (a.bpm or 1) * sm_count()
    g = Gpu(H, s, w, prm, nblk, fast=(a.fast or FAST))
    r = model_line(n, w, prm)
    print(prm.text() + "; blocks=%d" % nblk)
    print("model: expected solutions hit per round E_lo = %.6e, p_lo = %.6e (one solve per 2^%.2f rounds); "
          "collisions per round %.1f, |T1| %.1f" % (r["E_lo"], r["p_lo"], r["neg_log2_p"], prm.J * r["collisions"], prm.L), flush=True)
    truth = read_truth(a.truth, n) if a.truth else None
    if truth is not None:
        print("model: the planted error is found in a round with probability %.6e" % model.fixed_hit(n, n // 2, w, prm.b, prm.a, prm.lam, prm.J))
    g.reset()
    t0 = time.time()
    k = 0
    while time.time() - t0 < a.max_sec:
        g.launch(seed=a.seed + 104729 * k, max_rounds=(1 << 31) - 1, mode=3, seconds=0.5,
                 flags=(64 if truth is not None else 0), target=truth)
        k += 1
    el = time.time() - t0
    st = g.stats()
    use = max(st["use"], 1)
    print("rounds %d in %.1f s (%.0f/s per card); rank failures %d, aborts %d" % (st["use"], el, st["use"] / el, st["rank"], st["abort"]))
    print("distinct solutions per round %.6e (model lower bound %.6e, ratio %.2f); rounds with a solution %.6e (model p_lo %.6e, ratio %.2f)" % (
        st["dist"] / use, r["E_lo"], (st["dist"] / use) / r["E_lo"], st["rs"] / use, r["p_lo"], (st["rs"] / use) / r["p_lo"]))
    print("solutions with multiplicity %d, failed Q-label checks %d, reported to the host %d" % (st["hit"], st["badq"], st["rep"]))
    if truth is not None:
        print("planted error: found in %d rounds (%.6e per round), %d times with multiplicity" % (st["rt"], st["rt"] / use, st["tgt"]))
    print("lists per round: |T1| %.1f, |T2| %.1f (model %.1f); collisions per round %.1f (model %.1f)" % (
        st["sumT1"] / use, st["sumT2"] / use, prm.L, st["coll"] / use, prm.J * r["collisions"]))
    cyc = max(st["cycles"], 1)
    print("time per round %.2f us per block; share of block-cycles: elimination %.1f%%, preparation %.1f%%, level-1 insert %.1f%%, "
          "lists %.1f%%, projections %.1f%%" % (1e6 * cyc / g.ticks / use, 100 * st["elim"] / cyc, 100 * st["prep"] / cyc,
                                               100 * st["ins"] / cyc, 100 * st["lst"] / cyc, 100 * st["prj"] / cyc))
    reps = g.reported()
    good = sum(1 for e, _r, _b in reps if ref.valid(H, s, e, w))
    print("reported solutions checked against H and s: %d of %d valid" % (good, len(reps)))
    return good == len(reps)


def mode_bench(path, a):
    H, s, w = ref.read_challenge(path)
    n = H.shape[1]
    M = n // 2
    prm = Params(n, w, a.b, a.a, a.lam, a.j)
    nblk = (a.bpm or 1) * sm_count()
    g = Gpu(H, s, w, prm, nblk, fast=(a.fast or FAST))
    print(prm.text() + "; blocks=%d; device memory %.2f GB; %d stream processors" % (nblk, g.byt / 2 ** 30, sm_count()))
    g.reset()
    t0 = time.time()
    while time.time() - t0 < a.max_sec:
        g.launch(seed=a.seed, max_rounds=(1 << 31) - 1, mode=2, seconds=0.5)
    st = g.stats()
    el = time.time() - t0
    print("elimination only: %d rounds in %.1f s -> %.0f rounds/s per card; wrong words in %d of %d rounds" % (
        st["chk"], el, st["chk"] / el, st["badpiv"], st["chk"]))
    g.reset()
    t0 = time.time()
    while time.time() - t0 < a.max_sec:
        g.launch(seed=a.seed, max_rounds=(1 << 31) - 1, mode=3, seconds=0.5)
    st = g.stats()
    el = time.time() - t0
    use = max(st["use"], 1)
    r = model_line(n, w, prm)
    print("whole round: %d rounds in %.1f s -> %.0f rounds/s per card; rank failures %d, aborts %d" % (st["use"], el, st["use"] / el, st["rank"], st["abort"]))
    print("|T1| %.1f, |T2| %.1f per round (model %.1f); collisions per round %.1f (model %.1f)" % (
        st["sumT1"] / use, st["sumT2"] / use, prm.L, st["coll"] / use, prm.J * r["collisions"]))
    cyc = max(st["cycles"], 1)
    print("time per round %.2f us per block; share of block-cycles: elimination %.1f%%, preparation %.1f%%, level-1 insert %.1f%%, "
          "lists %.1f%%, projections %.1f%%" % (1e6 * cyc / g.ticks / use, 100 * st["elim"] / cyc, 100 * st["prep"] / cyc,
                                               100 * st["ins"] / cyc, 100 * st["lst"] / cyc, 100 * st["prj"] / cyc))
    reps = g.reported()
    good = sum(1 for e, _r, _b in reps if ref.valid(H, s, e, w))
    print("solutions found %d with multiplicity; reported %d, of which %d valid against H and s" % (st["hit"], len(reps), good))


def forced_permutation(sup, rest, prm, rng):
    """column order of one forced round: the first M columns form the information set, made of random columns
    and of the planted columns that must lie in the residual; the planted columns that follow are outside
    columns, b of them in the left half of the window and b in the right half"""
    M, b, h0 = prm.M, prm.b, prm.h0
    n = 2 * M
    sup = list(sup)
    others = rng.permutation(rest).tolist()
    in_res = rng.choice(sup, len(sup) - 2 * b, replace=False).tolist()
    in_win = [c for c in sup if c not in in_res]
    left, right = in_win[:b], in_win[b:]
    lead = M - len(in_res)
    if lead < 0 or len(others) < lead + h0 - b:
        raise ValueError("the planted error does not fit the forced pattern")
    seq = others[:lead] + in_res + left + others[lead:lead + h0 - b] + right + others[lead + h0 - b:]
    assert sorted(seq) == list(range(n))
    return np.asarray(seq, dtype=np.uint32)


def mode_forced(path, a):
    """prescribed rounds in which b planted columns lie in each half of the window and the other planted
    columns in the residual.  The kernel sets alpha to the Q label of one representation of the target and
    keeps projection 0 away from the target's residual rows, so every block must find the target."""
    H, s, w = ref.read_challenge(path)
    n = H.shape[1]
    truth = read_truth(a.truth, n)
    if not ref.valid(H, s, truth, w):
        raise ValueError("the truth file is not a solution of the instance")
    prm = Params(n, w, a.b, a.a, a.lam, a.j, dsrep=64)
    nblk = (a.bpm or 1) * sm_count()
    g = Gpu(H, s, w, prm, nblk, fast=(a.fast or FAST))
    print(prm.text() + "; blocks=%d" % nblk)
    sup = np.nonzero(truth)[0]
    rest = np.nonzero(1 - truth)[0]
    t_res = int(len(sup)) - 2 * prm.b
    reps = model.representations(prm.h0, prm.b, prm.b) * model.representations(prm.h1, prm.b, prm.b)
    lam, J, m = prm.lam, prm.J, prm.M - prm.a
    q = math.comb(m - t_res, lam) / math.comb(m, lam) if m - t_res >= lam else 0.0
    print("target: weight %d, %d + %d positions in the window halves, %d in the residual; ordered representations %d" % (
        int(len(sup)), prm.b, prm.b, t_res, reps))
    print("model: representations passing the forced alpha 1 + %.4f by chance; each is captured by one of the other "
          "%d projections with probability %.4f, so %.4f target hits per round are expected" % (
              (reps - 1) / 2 ** prm.a, J - 1, q, 1 + ((reps - 1) / 2 ** prm.a) * (1 + (J - 1) * q) + (J - 1) * q))
    rng = np.random.default_rng(a.seed)
    g.reset()
    t0 = time.time()
    perm = np.stack([forced_permutation(sup, rest, prm, rng) for _ in range(nblk)])
    for k in range(a.rounds):
        g.launch(seed=(k << 32) | 1, max_rounds=1, mode=5, seconds=60.0, perm=perm, flags=1 + 4 + 64 + 128, target=truth)
    el = time.time() - t0
    st = g.stats()
    reps_out = g.reported()
    good = sum(1 for e, _r, _b in reps_out if ref.valid(H, s, e, w))
    same = sum(1 for e, _r, _b in reps_out if np.array_equal(e, truth))
    print("%d prescribed rounds in %.1f s: target found in %d rounds; target hits %d (%.3f per round); "
          "distinct solutions %d; reported %d, %d valid against H and s, %d of them the target" % (
              st["use"], el, st["rt"], st["tgt"], st["tgt"] / max(st["use"], 1), st["dist"], len(reps_out), good, same))
    ok = (st["use"] == a.rounds * nblk) and (st["rt"] == st["use"]) and (good == len(reps_out)) and (st["badq"] == 0)
    print("RESULT:", "PASS" if ok else "FAIL")
    return ok


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("mode", choices=["plant", "check", "solve", "stat", "bench", "forced", "best"])
    ap.add_argument("paths", nargs="*")
    ap.add_argument("--b", type=int, default=2)
    ap.add_argument("--a", type=int, default=6)
    ap.add_argument("--lam", type=int, default=6)
    ap.add_argument("--j", type=int, default=4)
    ap.add_argument("--seed", type=int, default=1)
    ap.add_argument("--seed-time", action="store_true", help="the seed from a time stamp, the process, the host and the card (PROJ_CARD), hashed")
    ap.add_argument("--status", default=None, help="a file with the progress of a solve, rewritten every five seconds")
    ap.add_argument("--max-sec", type=float, default=10.0)
    ap.add_argument("--bpm", type=int, default=0)
    ap.add_argument("--truth", default=None)
    ap.add_argument("--rounds", type=int, default=5)
    ap.add_argument("--first", type=int, default=0)
    ap.add_argument("--candcap", type=int, default=200000)
    ap.add_argument("--dcap", type=int, default=64)
    ap.add_argument("--dsrep", type=int, default=512)
    ap.add_argument("--m", type=int)
    ap.add_argument("--w", type=int)
    ap.add_argument("--n", type=int)
    ap.add_argument("--fast", action="store_true", help="joins by sorted buckets (sd590_fast.cu)")
    a = ap.parse_args()
    if a.mode == "plant":
        mode_plant(a)
        return
    if a.mode == "best":
        best(a.n, a.w, bs=tuple(a.b) if isinstance(a.b, tuple) else (1, 2, 3))
        return
    if a.mode == "check":
        sys.exit(0 if mode_check(a.paths[0], a) else 1)
    if a.mode == "solve":
        sys.exit(0 if mode_solve(a.paths[0], a.paths[1] if len(a.paths) > 1 else None, a) else 1)
    if a.mode == "stat":
        sys.exit(0 if mode_stat(a.paths[0], a) else 1)
    if a.mode == "bench":
        mode_bench(a.paths[0], a)
        return
    if a.mode == "forced":
        sys.exit(0 if mode_forced(a.paths[0], a) else 1)


if __name__ == "__main__":
    main()
