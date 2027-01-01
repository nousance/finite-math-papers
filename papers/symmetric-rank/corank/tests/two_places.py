"""Reproduce the width-two border example over ℚ in the rank-loss article.

All discrete layer counts, invariant factors and characteristic polynomials
below are checked with integers. The displayed density totals use floats.
"""
from itertools import combinations, product
from math import gcd, log, sqrt


def determinant(matrix):
    if not matrix:
        return 1
    return sum((-1)**i * x * determinant([row[:i]+row[i+1:] for row in matrix[1:]])
               for i, x in enumerate(matrix[0]) if x)


def invariant_factors(matrix):
    """Recover Smith factors as ratios of determinantal divisors."""
    factors = []
    prev = 1
    for size in range(1, len(matrix)+1):
        divisor = 0
        for rows in combinations(range(len(matrix)), size):
            for cols in combinations(range(len(matrix[0])), size):
                value = determinant([[matrix[i][j] for j in cols] for i in rows])
                divisor = gcd(divisor, value)
        factor, rem = divmod(divisor, prev)
        assert rem == 0 and factor > 0
        factors.append(factor)
        prev = divisor
    return factors


def charpoly(matrix, x):
    return determinant([[x*(i == j)-y for j, y in enumerate(row)] for i, row in enumerate(matrix)])


def tail(height, d, offset):
    return sum(max(0, height-j) for j in range(offset+2, offset+2*d+2))


def main():
    a = [[0, 2], [2, 5]]
    b = [[0, 2, 2, 2], [2, 5, 0, 0], [2, 0, -5, -4], [2, 0, -4, -5]]
    assert determinant(a) == -4 and determinant(b) == 4
    stages = [a, [row[:3] for row in b[:2]], b[:2], b]
    factors = list(map(invariant_factors, stages))
    assert factors == [[1, 4], [1, 2], [1, 2], [1, 1, 1, 4]]
    finite = [[5+sum(f % layer == 0 for f in step) for step in factors] for layer in (2, 4)]
    assert finite == [[6, 6, 6, 6], [6, 5, 5, 6]]
    gram = [[sum(x*y for x, y in zip(r, s, strict=True)) for r in stages[1]]
            for s in stages[1]]
    assert gram == [[8, 10], [10, 29]]

    def cubic(x):
        return x**3 + 4*x**2 - 57*x + 4

    # Sufficient interpolation points for the polynomials of degree at most four.
    for x in range(5):
        assert charpoly(b, x) == (x+1)*cubic(x)
        assert charpoly(gram, x) == (x-4)*(x-33)
    assert cubic(-20) < 0 < cubic(-1)
    assert cubic(0) > 0 > 1+40-5700+4000
    assert cubic(1) < 0 < cubic(20)
    # The second addition adds a positive semidefinite term to the Gram matrix.
    layers = finite + [[6, 5, 5, 6]]
    costs = []
    for before, middle, both, final in layers:
        diff = tail(final, 2, 0)-tail(before, 2, 2)
        charges = [8*int(before == middle), 8*int(middle == both)]
        assert diff == 7 and diff <= sum(charges)
        costs.append((diff, *charges))
    assert costs == [(7, 8, 8), (7, 0, 8), (7, 0, 8)]
    alpha = log((5+sqrt(41))/8)
    totals = [sum(v*w for v, w in zip(col, (log(2), log(2), alpha), strict=True))/(14*log(14))
              for col in zip(*costs, strict=True)]
    print("Finite factors", factors, "densities", costs)
    print("Increase and sum of two charges", totals[0], totals[1]+totals[2])

    checks = 0
    for d in range(1, 51):
        for k in range(1, 12*d+1):
            assert 2*tail(k, d, 0)-tail(k, 2*d, 0) <= 2*d*k*log(2)
            for h, u in product((1, 2), range(6)):
                count = sum(k >= s+1-h for s in range(2+u, 2*d+2+u))
                assert count == min(2*d, max(0, k-u+h-2))
                checks += 1
    print("Interval counts checked", checks)


if __name__ == "__main__":
    main()
