"""Checks for Section 6 of the paper. Standard library only.  python3 random_types.py > random_types.txt

One block of b slots, all labels lost. A type is given by its coordinates e_2, ..., e_b, with weights 2, ..., b.
V_n is spanned by the monomials of weight at most n. The first column of the table uses Part 3 and the
condition N(n-2) <= h in Part 4 of Theorem 6.1, the second the sharper form of Part 4."""
import random
from fractions import Fraction as F
from itertools import combinations
from math import factorial, prod

P = (1 << 61) - 1
ok = True
def report(text, good):
    global ok
    ok &= bool(good)
    print("ok  " if good else "FAIL", text)

def monomials(b, n):
    out = [((), 0)]
    for w in range(2, b + 1):
        out = [(m + (k,), s + w * k) for m, s in out for k in range((n - s) // w + 1)]
    return [m for m, _ in out]
def N(b, n):
    return len(monomials(b, n)) if n >= 0 else 0

def reduce_rows(rows, one, inv, red):
    """Gauss elimination. Returns the pivot columns and the reduced rows."""
    rows = [r[:] for r in rows]; piv = []
    for c in range(len(rows[0])):
        k = len(piv)
        p = next((i for i in range(k, len(rows)) if red(rows[i][c]) != 0), None)
        if p is None: continue
        rows[k], rows[p] = rows[p], rows[k]
        q = inv(rows[k][c]); rows[k] = [red(x * q) for x in rows[k]]
        for i in range(len(rows)):
            if i != k and red(rows[i][c]) != 0:
                f = rows[i][c]; rows[i] = [red(x - f * y) for x, y in zip(rows[i], rows[k])]
        piv.append(c)
        if len(piv) == len(rows): break
    return piv, rows[:len(piv)]
def rank_mod(rows):
    return len(reduce_rows(rows, 1, lambda x: pow(x, P - 2, P), lambda x: x % P)[0])
def null_space(rows):
    piv, R = reduce_rows(rows, F(1), lambda x: 1 / x, lambda x: x)
    out = []
    for c in range(len(rows[0])):
        if c not in piv:
            v = [F(0)] * len(rows[0]); v[c] = F(1)
            for i, q in enumerate(piv): v[q] = -R[i][c]
            out.append(v)
    return out

def second_order(b, n, pts):
    """Value and all first derivatives of every monomial at the points, modulo P."""
    M = monomials(b, n); rows = []
    for y in pts:
        for j in [None] + list(range(b - 1)):
            row = []
            for m in M:
                v = 1
                for i, k in enumerate(m):
                    if i == j: v = v * k * pow(y[i], k - 1, P) % P if k else 0
                    else: v = v * pow(y[i], k, P) % P
                row.append(v)
            rows.append(row)
    return rows

def enough(b, h):
    d = b
    while N(b, d) < h + b: d += 1
    return min(max(4 * h, 2 * b), 2 * d)
def closed_lower(b, h):
    """Least size that Parts 3 and 4 (simple form) of Theorem 6.1 leave open."""
    n = 1
    while N(b, n - 1) <= h: n += 1
    return max(n, 2 * b)
def rank_lower(b, h, rng):
    """Least n >= 2b whose V_n is not killed by second-order vanishing at one choice of h points."""
    pts = [[rng.randrange(1, P) for _ in range(b - 1)] for _ in range(h)]
    n = 1
    while rank_mod(second_order(b, n, pts)) == N(b, n): n += 1
    return max(n, 2 * b)
def batches(b, h):
    d = b
    while N(b, d) < h: d += 1
    return 4 * d

rng = random.Random(24)
print("Table: h types in one block of b slots. Every number is a number of trials per group.")
print("  b   h | at least, simple  | at least, rank | enough | worst case 2bh | four batches")
for b, hs in ((2, (1, 2, 5, 10)), (3, (1, 2, 3, 4, 6, 10, 20, 50)), (4, (1, 2, 5, 10, 20)), (5, (2, 5, 10, 20))):
    for h in hs:
        c, r, e = closed_lower(b, h), rank_lower(b, h, rng), enough(b, h)
        print(f"{b:3} {h:3} | {c:17} | {r:14} | {e:6} | {2*b*h:14} | {batches(b, h):12}")
        if not c <= r <= e <= 2 * b * h: report(f"order of the bounds at b={b}, h={h}", False)
report("lower bounds never exceed upper bounds in the table", True)
report("b = 2: the size is 4h for h = 1..12", all(rank_lower(2, h, rng) == enough(2, h) == 4 * h for h in range(1, 13)))
report("h <= b/2: the size is 2b for b = 2..12", all(enough(b, h) == 2 * b for b in range(2, 13) for h in range(1, b // 2 + 1)))

print("Growth: N(d) divided by d^(b-1) / ((b-1)! b!)")
for b in (3, 4, 5):
    print(f"  b={b}:", *[f"d={d}: {N(b, d) / (d ** (b - 1) / (factorial(b - 1) * factorial(b))):.3f}" for d in (20, 60, 120)])

def e_values(p):
    return [sum(prod(c, start=F(1)) for c in combinations(p, j)) for j in range(2, len(p) + 1)]
def types(b, den):
    """All types with entries in (1/den)Z, up to order."""
    def rec(k, rest, top):
        if k == 1:
            if rest <= top: yield (rest,)
            return
        for a in range(min(rest, top), -1, -1):
            for r in rec(k - 1, rest - a, a): yield (a,) + r
    return [tuple(F(a, den) for a in t) for t in rec(b, den, den)]
def value(f, M, y):
    return sum(c * prod((x ** k for x, k in zip(y, m)), start=F(1)) for c, m in zip(f, M) if c)

print("Part 1 of Theorem 6.1: common zeros, on a grid of types, of the polynomials of weight d that vanish at the target")
for b, h, den in ((3, 4, 60), (3, 10, 60), (4, 5, 30)):
    d = b
    while N(b, d) < h + b: d += 1
    grid = types(b, den)
    inner = [t for t in grid if min(t) > 0 and len(set(t)) == b]
    for _ in range(3):
        target = rng.sample(inner, h); M = monomials(b, d)
        ys = [e_values(t) for t in target]
        basis = null_space([[prod((x ** k for x, k in zip(y, m)), start=F(1)) for m in M] for y in ys])
        zeros = [t for t in grid if all(value(f, M, e_values(t)) == 0 for f in basis)]
        report(f"b={b} h={h} d={d}: {len(basis)} polynomials, {len(grid)} types on the grid, common zeros are the target", sorted(zeros) == sorted(target))

print("Blocks of 3, three types not on a line: the polynomial of weight 9 in the proof of Proposition 6.3")
# polynomials in x = e_2 and c = z - q(x), stored as {(i, j): coefficient of x^i c^j}
def add(p, q, s=1):
    r = dict(p)
    for k, v in q.items(): r[k] = r.get(k, F(0)) + s * v
    return {k: v for k, v in r.items() if v}
def mul(p, q):
    r = {}
    for (a, b_), v in p.items():
        for (c, d), w in q.items(): r[a + c, b_ + d] = r.get((a + c, b_ + d), F(0)) + v * w
    return {k: v for k, v in r.items() if v}
def ev(p, x, c):
    return sum(v * x ** i * c ** j for (i, j), v in p.items())
def lagrange(us, vs):
    r = {}
    for i, u in enumerate(us):
        t = {(0, 0): vs[i]}
        for j, w in enumerate(us):
            if j != i: t = mul(t, {(1, 0): 1 / (u - w), (0, 0): -w / (u - w)})
        r = add(r, t)
    return r
grid = types(3, 60); inner = [t for t in grid if min(t) > 0 and len(set(t)) == 3]; done = 0
while done < 6:
    target = rng.sample(inner, 3); pts = [e_values(t) for t in target]; us = [y[0] for y in pts]
    if len(set(us)) < 3: continue
    q = lagrange(us, [y[1] for y in pts]); a = q.get((2, 0), F(0))
    if not a: continue
    X, C = {(1, 0): F(1)}, {(0, 1): F(1)}; Z = add(C, q)              # z = c + q(x)
    Q = mul(add(Z, {(1, 0): q.get((1, 0), F(0)), (0, 0): q.get((0, 0), F(0))}, -1), {(0, 0): 1 / a})   # equals x^2 on the curve, weight 3
    Pi = {(0, 0): F(1)}
    for u in us: Pi = mul(Pi, add(X, {(0, 0): -u}))
    S = mul(Pi, Pi); R = {}                                            # S(x) with x^2 replaced by Q
    for (i, _), v in S.items():
        t = {(i % 2, 0): v}
        for _ in range(i // 2): t = mul(t, Q)
        R = add(R, t)
    slope = [sum(v * u ** i for (i, j), v in R.items() if j == 1) for u in us]
    R = add(R, mul(C, lagrange(us, slope)), -1)                        # now the part linear in c vanishes at the three points
    lin = {(i, 0): v for (i, j), v in R.items() if j == 1}
    a1, rest = {}, dict(lin)                                           # divide by Pi
    while rest and max(i for i, _ in rest) >= 3:
        i = max(i for i, _ in rest); t = {(i - 3, 0): rest[i, 0]}; a1 = add(a1, t); rest = add(rest, mul(t, Pi), -1)
    A2 = {(i, j - 2): v for (i, j), v in R.items() if j >= 2}
    square = add(Pi, mul(C, mul(a1, {(0, 0): F(1, 2)})))
    B = add(A2, mul(a1, a1), F(-1, 4))
    identity = not rest and add(R, add(mul(square, square), mul(mul(C, C), B)), -1) == {}
    low = min(ev(B, e_values(t)[0], e_values(t)[1] - ev(q, e_values(t)[0], F(0))) for t in grid)
    M_ = max(F(0), -low) + 1
    # weight: write R + M c^2 in x and z
    W = {}
    cz = add({(0, 1): F(1)}, q, -1)
    for (i, j), v in add(R, mul(C, C), M_).items():
        t = {(i, 0): v}
        for _ in range(j): t = mul(t, cz)
        W = add(W, t)
    weight = max(2 * i + 3 * j for i, j in W)
    vals = [(ev(W, *e_values(t)), t) for t in grid]
    good = identity and weight == 9 and all(v >= 0 for v, _ in vals) and sorted(t for v, t in vals if v == 0) == sorted(target)
    report(f"target {[tuple(int(60 * x) for x in t) for t in target]}/60: weight {weight}, identity exact, positive on {len(grid) - 3} other types", good)
    done += 1
print("all checks passed" if ok else "SOME CHECKS FAILED")
raise SystemExit(not ok)
