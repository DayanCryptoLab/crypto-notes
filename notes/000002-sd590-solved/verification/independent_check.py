"""independent_check.py -- check an answer of a syndrome-decoding instance without the solver's code and
without any third-party library (plain Python).

usage: python -I independent_check.py <instance file> <answer file>

Instance file (format of https://decodingchallenge.org/syndrome, the file of SD_590_0 is included):
    line 1  "# n"        line 2  n            (number of columns of H)
    line 3  "# seed"     line 4  seed
    line 5  "# w"        line 6  w            (maximum weight of the error)
    line 7  a comment; then n/2 lines of n/2 digits each: line j is column n/2 + j of H without its
    identity part, i.e. character i of line j is H[i][n/2 + j].  So H = [I | M^T].
    then a comment, then one line of n/2 digits: the syndrome s.

Answer file: one line of n digits (the error vector e, one digit per column).

Accepted when: the answer has n digits, its weight is at most w, and the XOR of the columns of H at the
positions of its 1s equals s (which is H e = s over GF(2)).
"""
import sys


def read_instance(path):
    lines = [x.strip() for x in open(path, encoding="ascii").read().splitlines()]
    n, w = int(lines[1]), int(lines[5])
    m = n // 2
    assert lines[6].startswith("#"), "unexpected layout: line 7 should be a comment"
    cols = lines[7:7 + m]
    assert len(cols) == m and all(len(c) == m and set(c) <= {"0", "1"} for c in cols), "matrix part malformed"
    assert lines[7 + m].startswith("#"), "unexpected layout: a comment should follow the matrix"
    s = lines[8 + m]
    assert len(s) == m and set(s) <= {"0", "1"}, "syndrome malformed"
    return n, w, cols, s


def value(text):
    """a line of the file as an integer with bit i = character i"""
    v = 0
    for i, ch in enumerate(text):
        if ch == "1":
            v |= 1 << i
    return v


def check(instance, answer):
    n, w, cols, s = read_instance(instance)
    m = n // 2
    e = open(answer, encoding="ascii").read().split()
    assert len(e) >= 1, "the answer file is empty"
    e = e[0]
    assert len(e) == n and set(e) <= {"0", "1"}, "answer malformed (one digit per column is expected)"
    pos = [i for i in range(n) if e[i] == "1"]
    acc = 0
    for c in pos:
        if c < m:
            acc ^= 1 << c               # column c of the identity part: a single 1 at row c
        else:
            acc ^= value(cols[c - m])   # the stored column n/2 + c - m
    return {"n": n, "w_max": w, "weight": len(pos), "weight_ok": len(pos) <= w,
            "He_equals_s": acc == value(s), "accepted": (acc == value(s) and len(pos) <= w)}


if __name__ == "__main__":
    r = check(sys.argv[1], sys.argv[2])
    print("file %s: n=%d, weight %d (at most %d required), H*e == s: %s  ->  %s" % (
        sys.argv[2].replace("\\", "/").split("/")[-1], r["n"], r["weight"], r["w_max"], r["He_equals_s"],
        "ACCEPTED" if r["accepted"] else "REJECTED"))
    sys.exit(0 if r["accepted"] else 1)
