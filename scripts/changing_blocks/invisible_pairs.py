"""Tests of the examples behind the bounds, with exact fractions.

1. Part 2 of Theorem 1.1: the two mixtures with F(m,b)/2 types each have the same reports with labels
   lost in B, for every block B, and different reports with all labels kept.
2. Part 2 of Proposition 2.4: the two halves of the corners of a cube, 2^(m-b) types each, have the same
   reports for every pooled block through the first slot, but not for every pooled block.
3. The values of F(m,b)/2 in Table 1, compared with a search over all ways to split m into b-1 parts.
"""
from fractions import Fraction
from itertools import combinations, permutations, product
from math import factorial, prod


def counts(m, n):
    if m == 1:
        yield (n,)
        return
    for a in range(n + 1):
        for rest in counts(m - 1, n - a):
            yield (a,) + rest


def bound(m, b):
    return prod(factorial((m + j) // (b - 1)) for j in range(b - 1))


def splits(m, k):
    if k == 1:
        yield (m,)
        return
    for a in range(m + 1):
        for rest in splits(m - a, k - 1):
            yield (a,) + rest


def sign(g):
    return (-1) ** sum(g[i] > g[j] for i, j in combinations(range(len(g)), 2))


def shown(signed, n, B, pooled):
    """Whether some report of size n has a different probability on the two sides."""
    m, total = len(signed[0][1]), {}
    for a in counts(m, n):
        inside = sorted(a[i] for i in B)
        key = tuple(a[i] for i in range(m) if i not in B), sum(inside) if pooled else tuple(inside)
        c = factorial(n) // prod(map(factorial, a))
        total[key] = total.get(key, 0) + c * sum(s * prod(x**e for x, e in zip(p, a)) for s, p in signed)
    return any(total.values())


for m, b, top in ((3, 2, 7), (4, 2, 7), (4, 3, 7), (5, 3, 5), (5, 4, 5), (6, 4, 4)):
    part = [i % (b - 1) for i in range(m)]
    p = [Fraction(i + 1, m * (m + 1) // 2) for i in range(m)]
    signed = [(sign(g), [p[i] for i in g]) for g in permutations(range(m)) if all(part[g[i]] == part[i] for i in range(m))]
    assert len(signed) == bound(m, b) and sum(s for s, _ in signed) == 0
    lost = any(shown(signed, n, B, pooled) for n in range(1, top + 1) for B in combinations(range(m), b) for pooled in (0, 1))
    first = next((n for n in range(1, 12) if shown(signed, n, (), False)), None)
    print(f"m={m} b={b}: {len(signed) // 2:2d} types a side. Labels lost or block pooled, n <= {top}: "
          f"{'DIFFERENT' if lost else 'same reports'}. All labels kept: different from n = {first} on")

for m, b, top in ((3, 2, 7), (4, 2, 7), (4, 3, 7), (5, 2, 5), (5, 3, 5)):
    t, small, signed = m - b, Fraction(1, 4 * m), []
    for corner in product((0, 1), repeat=t + 1):
        free = [Fraction(1, m) + small * (corner[i] if i <= t else 0) for i in range(m - 1)]
        signed.append(((-1) ** sum(corner), [1 - sum(free)] + free))
    through = any(shown(signed, n, B, True) for n in range(1, top + 1) for B in combinations(range(m), b) if 0 in B)
    other = any(shown(signed, n, B, True) for n in range(1, top + 1) for B in combinations(range(m), b) if 0 not in B)
    print(f"m={m} b={b}: cube with {2**t} types a side. Pooled blocks through the first slot, n <= {top}: "
          f"{'DIFFERENT' if through else 'same reports'}. Other pooled blocks: {'different' if other else 'SAME'}")

for m in range(2, 10):
    for b in range(2, m + 1):
        assert bound(m, b) == min(prod(map(factorial, s)) for s in splits(m, b - 1))
        assert (2 ** (m - b + 1) < bound(m, b)) == (2 * b < m + 2) and 2 ** (m - b + 1) <= bound(m, b)
print("F(m,b) is the least product of factorials over all ways to split m into b-1 parts, for m <= 9:")
print("  ".join(f"F({m},{b})/2={bound(m, b) // 2}" for m, b in ((3, 2), (4, 2), (4, 3), (5, 2), (5, 3), (5, 4), (6, 3), (6, 4))))
