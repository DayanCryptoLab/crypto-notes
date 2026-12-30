"""proj_ref.py -- numpy reference for the two-level information-set-decoding round with random projections
(the algorithm of the document "SD-590 的经典 ISD 优化与有限码长复杂度估算").

Independent of the kernel: instances are read or planted, the systematic form of a round is recomputed with a
plain Gauss-Jordan elimination (row swaps allowed), and the lists of the round are built with Python
dictionaries.  `run_round` follows the text of the document step by step.

Instance files use the format of https://decodingchallenge.org/syndrome: n, seed, w, n/2 lines forming A with
H = [I | A], then the syndrome.
"""
import itertools
import numpy as np


# ---------------------------------------------------------------- instances
def read_challenge(path):
    with open(path, "r", encoding="ascii", errors="strict") as f:
        lines = [ln.strip() for ln in f.read().splitlines()]
    data = [ln for ln in lines if ln and not ln.startswith("#")]
    n, w = int(data[0]), int(data[2])
    m = n // 2
    M = np.array([[int(c) for c in ln] for ln in data[3:3 + m]], dtype=np.uint8)   # line j is column j of H outside the identity
    s = np.array([int(c) for c in data[3 + m]], dtype=np.uint8)
    if M.shape != (m, m) or len(s) != m or len(data) != 4 + m:
        raise ValueError("challenge file has not the expected shape")
    H = np.concatenate([np.eye(m, dtype=np.uint8), M.T], axis=1)                   # the challenge is H = [I | M^T]
    return H, s, w


def write_challenge(path, H, s, w, seed=0):
    m, n = H.shape
    if n != 2 * m or not np.array_equal(H[:, :m], np.eye(m, dtype=np.uint8)):
        raise ValueError("the challenge format needs H = [I | A]")
    with open(path, "w", newline="\n") as f:
        f.write("# n\n%d\n# seed\n%d\n# w\n%d\n" % (n, seed, w))
        f.write("# H^transpose (each line corresponds to column of H, the identity part is omitted)\n")
        for j in range(m):
            f.write("".join(map(str, H[:, m + j].tolist())) + "\n")
        f.write("# s\n" + "".join(map(str, s.tolist())) + "\n")


def plant(m, w, seed, identity_form=True):
    """a random parity-check matrix and a planted error of weight w; returns H, s = H e^T, e"""
    rng = np.random.default_rng(seed)
    if identity_form:
        A = rng.integers(0, 2, (m, m), dtype=np.uint8)
        H = np.concatenate([np.eye(m, dtype=np.uint8), A], axis=1)
    else:
        H = rng.integers(0, 2, (m, 2 * m), dtype=np.uint8)
    e = np.zeros(2 * m, dtype=np.uint8)
    e[rng.choice(2 * m, w, replace=False)] = 1
    return H, (H @ e) % 2, e


def syndrome(H, e):
    return (H @ np.asarray(e, dtype=np.uint8)) % 2


def valid(H, s, e, w):
    e = np.asarray(e, dtype=np.uint8)
    return int(e.sum()) <= w and np.array_equal(syndrome(H, e), s)


# ---------------------------------------------------------------- the round
def systematic(H, s, piv, out):
    """plain Gauss-Jordan: `piv[r]` is the original column that becomes the unit vector of row r, `out` lists
    the remaining columns; returns (Q, s') with Q = (D H)[:, out] in the order of `out`"""
    m = H.shape[0]
    A = np.concatenate([H[:, piv], H[:, out], s[:, None]], axis=1).astype(np.uint8)
    for r in range(m):
        k = np.nonzero(A[r:, r])[0]
        if len(k) == 0:
            raise ValueError("pivot columns are dependent")
        if k[0]:
            A[[r, r + k[0]]] = A[[r + k[0], r]]
        rows = np.nonzero(A[:, r])[0]
        rows = rows[rows != r]
        A[rows] ^= A[r]
    if not np.array_equal(A[:, :m], np.eye(m, dtype=np.uint8)):
        raise ValueError("elimination did not reach the identity")
    return A[:, m:2 * m].copy(), A[:, 2 * m].copy()


def base_lists(h, b, offset):
    """all vectors of weight <= b on positions offset..offset+h-1, as tuples of positions"""
    lists = [()]
    for wt in range(1, b + 1):
        lists += [tuple(offset + p for p in c) for c in itertools.combinations(range(h), wt)]
    return lists


def run_round(Q, sp, w, b, ra, alpha, projs):
    """one round on the systematic form H' = [Q | I] (rows = pivot rows, outside columns in order).

    ra:    the a pivot rows whose unit columns join the window (window position m + j <-> unit column of ra[j])
    alpha: the first-level label, a bits (bit j belongs to row ra[j])
    projs: list of J projections; a projection is a list of lam residual rows (rows not in ra)
    Returns a dict: T1, T2 as sorted lists of (left support, right support); the collisions as a list of
    (projection, T1 index, T2 index); and the solutions among them with their multiplicity."""
    m, mm = Q.shape
    if mm != m:
        raise ValueError("the reference expects n = 2k")
    a = len(ra)
    res_rows = [r for r in range(m) if r not in ra]
    win = m + a
    h0, h1 = win // 2, win - win // 2

    def qlab(sup):                      # label of a window vector on the a rows
        lab = 0
        for j, r in enumerate(ra):
            bit = 0
            for p in sup:
                bit ^= int(Q[r, p]) if p < m else (1 if p == m + j else 0)
            lab |= bit << j
        return lab

    def rvec(sup):                      # residual vector P x (as a set of rows), zero on the a rows
        acc = np.zeros(m, dtype=np.uint8)
        for p in sup:
            if p < m:
                acc ^= Q[:, p]
        acc[ra] = 0                                   # the residual lives on the rows that are not Q rows
        return acc

    s_a = sum(int(sp[r]) << j for j, r in enumerate(ra))
    s_m = np.zeros(m, dtype=np.uint8)
    for r in res_rows:
        s_m[r] = sp[r]

    left, right = base_lists(h0, b, 0), base_lists(h1, b, h0)
    by_label = {}
    for u in left:
        by_label.setdefault(qlab(u), []).append(u)
    T1, T2 = [], []
    for v in right:
        lv = qlab(v)
        for u in by_label.get(alpha ^ lv, ()):
            T1.append((u, v))
        for u in by_label.get(alpha ^ s_a ^ lv, ()):
            T2.append((u, v))
    T1.sort()
    T2.sort()

    def xsupp(e):
        u, v = e
        acc = set(u)
        acc ^= set(v)
        return acc

    cache = {}

    def data(e):
        if e not in cache:
            sup = xsupp(e)
            cache[e] = (sup, rvec(sup))
        return cache[e]

    collisions, solutions = [], []
    for j, S in enumerate(projs):
        tgt = sum(int(s_m[r]) << i for i, r in enumerate(S))

        def plab(e):
            return sum(int(data(e)[1][r]) << i for i, r in enumerate(S))

        index = {}
        for i1, e1 in enumerate(T1):
            index.setdefault(plab(e1), []).append(i1)
        for i2, e2 in enumerate(T2):
            for i1 in index.get(tgt ^ plab(e2), ()):
                e1 = T1[i1]
                collisions.append((j, i1, i2))
                x = xsupp(e1) ^ xsupp(e2)
                y = data(e1)[1] ^ data(e2)[1] ^ s_m
                if len(x) + int(y.sum()) <= w:
                    # the window vector must really satisfy Q x = s_a
                    lab = 0
                    for p in x:
                        lab ^= qlab((p,))
                    if lab != s_a:
                        raise AssertionError("a candidate does not satisfy Q x = s_a")
                    solutions.append((j, i1, i2, tuple(sorted(x)), tuple(np.nonzero(y)[0].tolist())))
    return {"T1": T1, "T2": T2, "collisions": collisions, "solutions": solutions, "h0": h0, "h1": h1,
            "s_a": s_a, "res_rows": res_rows}


def error_vector(Q, sp, ra, x, y_rows, piv, out):
    """a candidate given by window positions and residual rows, in original coordinates"""
    m = Q.shape[0]
    e = np.zeros(2 * m, dtype=np.uint8)
    for p in x:
        e[out[p] if p < m else piv[ra[p - m]]] = 1
    for r in y_rows:
        e[piv[r]] = 1
    return e
