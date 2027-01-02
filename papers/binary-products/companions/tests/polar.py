"""Exact polar pairs, ranks of dilates and the ternary Fourier identities."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product

from .sections import determinant, rank

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def signed_vectors(d):
    return [x for x in product([-1, 0, 1], repeat=d) if next((a for a in x if a), 0) == 1]


def transpose(matrix):
    return tuple(zip(*matrix, strict=True))


def dot(x, y):
    return sum(i * j for i, j in zip(x, y, strict=True))


def product_bound(a, b, r, h):
    excess = max(0, a * b - 2 * r * 3**h)
    return excess * excess <= 3**h * a * b


def invertible(labels, dim):
    selected = []
    for word in labels:
        if rank([*selected, word]) > len(selected):
            selected.append(word)
            if len(selected) == dim:
                return selected
    return []


def solve(columns, point):
    rows = transpose(columns)
    den = determinant(rows)
    return tuple(Fraction(determinant(rows[:k] + (point,) + rows[k + 1:]), den)
                 for k in range(len(rows)))


def mod_rank(arr):
    pivots = {}
    for v in arr:
        v = [int(i) % 3 for i in v]
        for j, x in enumerate(v):
            if not x:
                continue
            if j not in pivots:
                pivots[j] = [i * x % 3 for i in v]
                break
            v[:] = [(a - x * b) % 3 for a, b in zip(v, pivots[j], strict=True)]
    return len(pivots)


def polar_pairs(d):
    # Fix independent rows. All columns are then different ternary labels.
    # A maximiser contains zero and is closed under negation on both sides.
    labels = signed_vectors(d)
    tested = Counter()
    best = 0
    sizes = set()
    basis_cache = {}
    for count in range(d, len(labels) + 1):
        for choice in combinations(range(len(labels)), count):
            y = [labels[i] for i in choice]
            basis = tuple(invertible(y, d))
            if not basis:
                continue
            if basis not in basis_cache:
                # Each candidate row is uniquely determined by answers there.
                # Record precisely which possible columns it is compatible with.
                candidates = []
                for point in labels:
                    x = solve(basis, point)
                    assert [dot(x, b) for b in basis] == list(point)
                    values = tuple(dot(x, z) for z in labels)
                    support = sum(1 << i for i, v in enumerate(values) if v in (-1, 0, 1))
                    candidates.append((support, values))
                basis_cache[basis] = candidates
            mask = sum(1 << i for i in choice)
            reduced = [
                tuple(int(values[j]) for j in choice)
                for support, values in basis_cache[basis] if support & mask == mask
            ]
            h = mod_rank(reduced)
            a, b = 2 * len(reduced) + 1, 2 * count + 1
            assert product_bound(a, b, d, h)
            entries = 4 * sum(v * v for row in reduced for v in row)
            assert 3 * entries <= 4 * d * 3**h
            assert (2 * a * b - 3 * entries)**2 <= 4 * a * b * 3**h
            tested[h] += 1
            if a * b > best:
                best = a * b
                sizes.clear()
            if a * b == best:
                sizes.add((a, b))
    print("rank", d, "sets by modular rank", dict(tested), "maximum", best,
          "sizes", sorted(sizes), "axes", (2 * d + 1) * 3**d)
    return best


def harmonics(p):
    h = (p - 1) // 2
    centred = [i if i <= h else i - p for i in range(p)]
    m = next(k for k in range(1, p) if pow(2, k, p) == 1)
    observed = rank([[centred[(x * y) % p] for y in range(p)] for x in range(1, p)])
    expected = h if m % 2 == 0 else h - h // m
    assert observed == expected
    nonnegative = rank([[(x * y) % p - h for y in range(p)] for x in range(1, p)])
    assert nonnegative == h + 1
    if p in (3, 5, 7, 17, 31, 73):
        print("p", p, "order", m, "centred span", observed, "nonnegative span", nonnegative)


def orthogonality(d):
    values = list(product(range(3), repeat=d))
    N = len(values)
    c = {x: [2 if dot(x, y) % 3 == 0 else -1 for y in values] for x in values}
    h = {x: [(dot(x, y) + 1) % 3 - 1 for y in values] for x in values}
    for x, y in product(values, repeat=2):
        opp = (y == tuple(-i % 3 for i in x))
        assert dot(c[x], c[y]) == 2 * N * ((x == y) + opp)
        assert 3 * dot(h[x], h[y]) == 2 * N * ((x == y) - opp)
    print(d, "orthogonality pairs", N * N)


if __name__ == "__main__":
    assert polar_pairs(1) == 9
    assert polar_pairs(2) == 49
    assert polar_pairs(3) == 195
    for d in range(5):
        orthogonality(d)
    for p in range(3, 100, 2):
        if all(p % k for k in range(2, p)):
            harmonics(p)
