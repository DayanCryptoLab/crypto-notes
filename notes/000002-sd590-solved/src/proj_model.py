"""proj_model.py -- probability and cost model of the two-level ISD round with random projections
(the model of the document "SD-590 的经典 ISD 优化与有限码长复杂度估算"), for any (n, k, w).

usage: python -I proj_model.py            reproduces the document's table and its decomposition

Round: window of k + a columns in two halves h0, h1; base tables = all vectors of weight <= b in a half;
level 1 joins left and right base vectors on a random label of a bits (two lists T1, T2, so that the
window vector x = v + v' satisfies Q x = s_a); level 2 joins T1 with T2 on lam residual coordinates,
repeated for J independently drawn projections.  A candidate is accepted when wt(x) + wt(y) <= w.
"""
from functools import lru_cache
import math
from math import comb, expm1, log1p, log2

BLOCK = 6                      # M4RI block length used by the estimator for the elimination cost


@lru_cache(None)
def volume(length, limit):
    return sum(comb(length, j) for j in range(min(length, limit) + 1))


def representations(length, weight, b):
    """ordered ways to write a fixed vector of `weight` ones on `length` positions as the sum of two
    vectors of weight <= b (positions outside the support may be shared and cancel)"""
    return sum(comb(weight, u) * volume(length - weight, b - max(u, weight - u))
               for u in range(weight + 1))


@lru_cache(None)
def _projection(m, lam, J):
    """for t = 0..m: (shell * g_t, min(shell, J * avoiding))  -- see the document"""
    covered, union = [], []
    for t in range(m + 1):
        shell = comb(m, t)
        avoiding = comb(m - lam, t)
        q = avoiding / shell
        g = 1.0 if q == 1.0 else -expm1(J * log1p(-q))
        covered.append(shell * g)
        union.append(min(shell, J * avoiding))
    return covered, union


def analyse(n, k, w, b, a, lam, J, *, exact=False, max_window_only=False, extra_collision_check=False):
    """the model of one round for parameters (b, a, lam, J); returns a dict with
    memory (MiB), log2 of the round cost, of 1/p_lo and of the bit-operation count, E_lo, U"""
    r = n - k
    h0 = (k + a) // 2
    h1 = k + a - h0
    m = r - a
    A, B = volume(h0, b), volume(h1, b)
    L = A * B // 2**a
    G = (BLOCK**2 + 2**BLOCK + r - BLOCK) * ((n + BLOCK - 1) // BLOCK)
    collisions = L**2 // 2**lam
    round_cost = G + 2 * (A + B + L) + J * (2 * L + collisions)
    if extra_collision_check:
        round_cost += J * collisions
    memory_mib = n * (A + B + 2 * L + r + 2**BLOCK) / (8 * 2**20)

    covered, union = _projection(m, lam, J)
    expected_lower, U = 0.0, 0.0
    weights = [2 * b] if max_window_only else range(2 * b + 1)
    for i in weights:
        for j in weights:
            remaining_weight = w - i - j
            if remaining_weight < 0 or (exact and remaining_weight > m):
                continue
            limit = min(m, remaining_weight)
            window_count = comb(h0, i) * comb(h1, j)
            scale = window_count / 2**r
            reps = representations(h0, i, b) * representations(h1, j, b)
            mu = reps / 2**a
            p_repr = mu / (1 + mu - 2**(-a))
            residual_weights = [limit] if exact else range(limit + 1)
            expected_lower += scale * p_repr * sum(covered[t] for t in residual_weights)
            U += scale * sum(union[t] for t in residual_weights)
    p_lower = expected_lower - U**2 / 2
    if p_lower <= 0:                 # on tiny instances the Bonferroni bound is vacuous; E_lo and U stay meaningful
        return {"memory_mib": memory_mib, "log2_cost": log2(round_cost), "neg_log2_p": math.inf,
                "log2_time": math.inf, "E_lo": expected_lower, "U": U, "p_lo": 0.0, "A": A, "B": B, "L": L,
                "collisions": collisions, "round_cost": round_cost, "h0": h0, "h1": h1, "m": m}
    return {"memory_mib": memory_mib, "log2_cost": log2(round_cost), "neg_log2_p": -log2(p_lower),
            "log2_time": log2(n * round_cost / p_lower), "E_lo": expected_lower, "U": U, "p_lo": p_lower,
            "A": A, "B": B, "L": L, "collisions": collisions, "round_cost": round_cost,
            "h0": h0, "h1": h1, "m": m}


def fixed_hit(n, k, w, b, a, lam, J):
    """probability that one fixed solution of weight exactly w is found in one round: the window weights
    follow the hypergeometric law of a random permutation, then the document's p_ij and g_t"""
    r = n - k
    h0 = (k + a) // 2
    h1 = k + a - h0
    m = r - a
    covered, _ = _projection(m, lam, J)
    total = 0.0
    for i in range(min(2 * b, w) + 1):
        for j in range(min(2 * b, w - i) + 1):
            t = w - i - j
            if t > m:
                continue
            ways = comb(h0, i) * comb(h1, j) * comb(m, t)
            reps = representations(h0, i, b) * representations(h1, j, b)
            mu = reps / 2**a
            total += ways / comb(n, w) * (mu / (1 + mu - 2**(-a))) * (covered[t] / comb(m, t))
    return total


def _document_check():
    N, K, W = 590, 295, 72
    for params in [(2, 12, 15, 13), (3, 21, 17, 24), (3, 19, 19, 18), (4, 26, 23, 48)]:
        r = analyse(N, K, W, *params)
        print(params, tuple(round(r[v], 4) for v in ("memory_mib", "log2_cost", "neg_log2_p", "log2_time")))
    example = (3, 21, 17, 24)
    print("仅计 (6,6)，恰重 72", round(analyse(N, K, W, *example, exact=True, max_window_only=True)["log2_time"], 4))
    print("全部窗口重量，恰重 72", round(analyse(N, K, W, *example, exact=True)["log2_time"], 4))
    print("全部窗口重量，至多 72", round(analyse(N, K, W, *example)["log2_time"], 4))
    print("每对碰撞额外检查一次", round(analyse(N, K, W, *example, extra_collision_check=True)["log2_time"], 4))


if __name__ == "__main__":
    _document_check()
