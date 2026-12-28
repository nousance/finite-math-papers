"""Checks for Section 3 of the paper. Run: uv run --quiet --with mpmath python -B collisions.py
Part 1, exact: the pairs of Table 2 and some others, with report laws added up over all count vectors.
Part 2, 80 digits: the collisions on the cosine curve for blocks of 2 to 6 slots, tested on every
product of power sums of degree at most n (these span the invariant polynomials)."""
from fractions import Fraction as F
from itertools import permutations
from math import factorial
from mpmath import mp, mpf, cos, pi

def vectors(n, m):
    if m == 1: yield (n,); return
    for a in range(n + 1):
        for r in vectors(n - a, m - 1): yield (a,) + r

def report_law(mix, n, blocks):
    """mix: list of (weight, p). Blocks are lists of slots. Labels are lost inside each block."""
    out = {}
    for a in vectors(n, sum(map(len, blocks))):
        c = factorial(n)
        for x in a: c //= factorial(x)
        key = tuple(tuple(sorted(a[i] for i in B)) for B in blocks)
        s = F(0)
        for w, p in mix:
            t = w * c
            for x, y in zip(a, p): t *= y ** x
            s += t
        out[key] = out.get(key, 0) + s
    assert sum(out.values()) == 1
    return out

def signed(xs):
    """Weights that kill every polynomial of degree at most len(xs)-2 in x."""
    w = []
    for i, x in enumerate(xs):
        d = 1
        for j, y in enumerate(xs):
            if j != i: d *= x - y
        w.append(1 / d)
    return w

def split(points, xs):
    o = sorted(range(len(xs)), key=lambda i: xs[i]); xs = [xs[i] for i in o]; points = [points[i] for i in o]
    w = signed(xs); s = sum(v for v in w if v > 0)
    return [(v / s, p) for v, p in zip(w, points) if v > 0], [(-v / s, p) for v, p in zip(w, points) if v < 0]

def first_difference(A, B, blocks, upto):
    for n in range(1, upto + 1):
        if report_law(A, n, blocks) != report_law(B, n, blocks): return n
    return None

print("Part 1, exact")
q = lambda d, *v: tuple(F(x, d) for x in v)
A = [(F(3, 14), q(36, 1, 17, 18)), (F(11, 14), q(36, 3, 11, 22))]
B = [(F(11, 14), q(36, 2, 13, 21)), (F(3, 14), q(36, 6, 7, 23))]
print("  one block of 3, h=2: first difference at n =", first_difference(A, B, [[0, 1, 2]], 10), "(claimed 9)")
A = [(F(3, 8), q(8, 1, 5, 2)), (F(5, 8), q(8, 3, 3, 2))]
B = [(F(1, 16), q(8, 0, 6, 2)), (F(15, 16), q(8, 2, 4, 2))]
print("  blocks of 2 and 1, h=2: first difference at n =", first_difference(A, B, [[0, 1], [2]], 7), "(claimed 6)")
A = [(F(49, 187), q(84, 1, 32, 51)), (F(138, 187), q(84, 7, 21, 56))]
B = [(F(5175, 39083), q(84, 0, 35, 49)), (F(17150, 26741), q(84, 5, 24, 55)), (F(6762, 29887), q(84, 11, 16, 57))]
print("  one block of 3, 2 against 3 atoms: first difference at n =", first_difference(A, B, [[0, 1, 2]], 13), "(claimed 12)")
circle = [(F(1), F(0)), (F(3, 5), F(4, 5)), (F(5, 13), F(12, 13)), (F(15, 17), F(8, 17)), (F(7, 25), F(24, 25))]
pts = [tuple((1 + e) / 4 for e in (c, -s, -c, s)) for c, s in circle]
xs = [1 - 8 * c * c * s * s for c, s in circle]           # cos(4 theta)
for k, claim in ((2, 4), (3, 8), (4, 12), (5, 16)):
    A, B = split(pts[:k], xs[:k])
    print(f"  one block of 4, {len(A)} against {len(B)} atoms: first difference at n =", first_difference(A, B, [[0, 1, 2, 3]], claim + 1), f"(claimed {claim})")

print("Part 2, 80 digits")
mp.dps = 80
def products(b, n):
    """exponents (a_2..a_b) with 2a_2+...+b a_b <= n"""
    def go(j, left):
        if j > b: yield (); return
        for a in range(left // j + 1):
            for r in go(j + 1, left - j * a): yield (a,) + r
    return go(2, n)
bad = 0; cases = 0
for b in range(2, 7):
    for N in range(2, 8):                                 # N nodes: N=2h is h against h, N=2h+1 is h against h+1
        th = [pi * (2 * i + 1) / (2 * N * b) for i in range(N)]
        pts = [[(1 + mpf(9) / 10 * cos(t + 2 * pi * i / b)) / b for i in range(b)] for t in th]
        assert all(abs(sum(p) - 1) < mpf(10) ** -70 and min(p) > 0 for p in pts)
        w = signed([cos(b * t) for t in th]); s = sum(v for v in w if v > 0); w = [v / s for v in w]
        P = [[None, None] + [sum(x ** j for x in p) * b ** (j - 1) for j in range(2, b + 1)] for p in pts]
        claim = b * (N - 1); low = high = mpf(0)
        for a in products(b, claim):
            deg = sum((j + 2) * e for j, e in enumerate(a)); t = mpf(0)
            for v, u in zip(w, P):
                z = v
                for j, e in enumerate(a): z *= u[j + 2] ** e
                t += z
            if deg < claim: low = max(low, abs(t))
            else: high = max(high, abs(t))
        ok = low < mpf(10) ** -60 and high > mpf(10) ** -25; bad += not ok; cases += 1
        if N in (4, 5): print(f"  b={b}, {N//2} against {N-N//2} atoms: largest difference below n={claim}: {mp.nstr(low, 2)}, at n={claim}: {mp.nstr(high, 2)}")
print(f"  {cases} cases, {bad} failures")
