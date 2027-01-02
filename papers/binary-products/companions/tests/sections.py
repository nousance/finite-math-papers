"""Exact integer checks on central sections, their spans and the second moment."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, combinations_with_replacement, product
from math import comb, factorial, gcd, prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def determinant(square):
    # Fraction-free elimination, including row swaps.
    a = [list(row) for row in square]
    sign = prev = 1
    n = len(a)
    for j in range(n - 1):
        if not a[j][j]:
            i = next((k for k in range(j + 1, n) if a[k][j]), None)
            if i is None:
                return 0
            a[i], a[j] = a[j], a[i]
            sign *= -1
        pivot = a[j][j]
        for i in range(j + 1, n):
            for l in range(j + 1, n):
                a[i][l] = (a[i][l] * pivot - a[i][j] * a[j][l]) // prev
        prev = pivot
    return sign * a[-1][-1]


def normal(basis):
    n = len(basis)
    x = basis[0]
    rows = [tuple(a - b for a, b in zip(y, x, strict=True)) for y in basis[1:]]
    coeffs = [
        (-1)**i * determinant(tuple(row[:i] + row[i + 1:] for row in rows))
        for i in range(n)
    ]
    div = gcd(*coeffs)
    if not div:
        return None
    if next(z for z in coeffs if z) < 0:
        div = -div
    a = tuple(z // div for z in coeffs)
    return a, sum(i * j for i, j in zip(a, x, strict=True))


def all_sections(n):
    vertices = tuple(product((0, 1), repeat=n))
    planes = Counter(filter(None, (normal(x) for x in combinations(vertices, n))))
    counted = Counter()
    central = Counter()
    linear = Counter()
    for (a, b), multiplicity in planes.items():
        size = sum(sum(i * j for i, j in zip(a, x, strict=True)) == b for x in vertices)
        support = sum(x != 0 for x in a)
        assert 1 <= multiplicity <= comb(size, n)
        assert n <= size <= (1 << (n - support)) * comb(support, support // 2)
        counted[size] += 1
        central[size] += 2 * b == sum(a)
        linear[size] += b == 0
    for size in counted:
        assert linear[size] * 2**n == size * counted[size]
    assert counted[2**(n - 1)] == 2 * n + 2 * comb(n, 2)
    assert central[2**(n - 1)] == 2 * comb(n, 2)
    return len(planes), dict(sorted(counted.items()))


def section_points(a):
    return [
        v for v in product((-1, 1), repeat=len(a))
        if sum(x * y for x, y in zip(a, v, strict=True)) == 0
    ]


def rank(rows):
    # Primitive elimination to control entry sizes even in long sign lists.
    pivots = {}
    for row in rows:
        v = row
        while any(v):
            i = next(j for j, z in enumerate(v) if z)
            if i not in pivots:
                pivots[i] = v
                break
            u = pivots[i]
            v = tuple(u[i] * x - v[i] * y for x, y in zip(v, u, strict=True))
            g = gcd(*v)
            if g > 1:
                v = tuple(x // g for x in v)
    return len(pivots)


def brute(n, bound):
    total = points = squares = trace = closed = 0
    for a in combinations_with_replacement(range(bound + 1), n):
        mult = factorial(n) // prod(factorial(f) for f in Counter(a).values())
        mult *= 2**(n - a.count(0))
        solutions = section_points(a)
        count = len(solutions)
        cols = list(zip(*solutions, strict=True))
        g2 = sum(sum(x * y for x, y in zip(u, v, strict=True))**2 for u in cols for v in cols)
        dim = rank(solutions)
        assert g2 * dim >= (n * count)**2
        if any(a):
            assert dim <= n - 1
        total += mult
        points += count * mult
        squares += count**2 * mult
        trace += g2 * mult
        if dim == n - 1:
            closed += mult
    assert total == (2 * bound + 1)**n
    return points, squares, trace, closed


def central_coefficient(k, b):
    # Inclusion-exclusion in (1 + x + ... + x^(2b))^k.
    if k == 0:
        return 1
    return sum(
        (-1)**i * comb(k, i) * comb(k * b - i * (2 * b + 1) + k - 1, k - 1)
        for i in range(k * b // (2 * b + 1) + 1)
    )


def by_moments(n, b):
    coefficients = [central_coefficient(i, b) for i in range(n + 1)]
    products = [
        2**n * comb(n, j) * coefficients[j] * coefficients[n - j]
        for j in range(n + 1)
    ]
    return (
        2**n * coefficients[n],
        sum(products),
        sum(x * (n - 2 * j)**2 for j, x in enumerate(products)),
    )


def example(n, b):
    counts = by_moments(n, b)
    if n <= 9:
        direct = brute(n, b)
        assert counts == direct[:3]
        print(n, b, "normal box", (2 * b + 1)**n, "closed", direct[-1])
    mean, second, trace = counts
    corrected = Q(trace, second) - Q(n**2, n - 1)
    assert corrected >= -Q(n * 4**n, (n - 1) * second)
    return float(Q(second * (2 * b + 1)**n, mean**2)), float(corrected)


if __name__ == "__main__":
    for n in range(2, 6):
        print("all closed affine sections by order and size", n, *all_sections(n))
    for n in range(2, 10):
        for bound in [1, 2, 3]:
            example(n, bound)
    print("order bound second/mean^2 trace/second-n^2/(n-1)")
    for n in [32, 64, 128, 256, 512]:
        for b in [2, 2**(n // 3)]:
            ratios = example(n, b)
            print(n, b, *(f"{x:.9f}" for x in ratios))
            if n >= 128:
                assert abs(ratios[0] - 2) < 5 / n
                assert abs(ratios[1]) < 5 / n
