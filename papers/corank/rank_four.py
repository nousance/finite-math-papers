"""Exact rank-four counts and the two candidate weights in Proposition 12.5.

The comparison of the weights is exact. Its implication for the worst rank
is asymptotic. No finite threshold for that implication is used here.
"""

from argparse import ArgumentParser
from fractions import Fraction
from math import comb, factorial


def partitions(n, k):
    """Stirling number of the second kind. Here k is at most eight."""
    return sum(
        (-1) ** (k - i) * comb(k, i) * i**n
        for i in range(k + 1)
    ) // factorial(k)


# Reduced labelled tables in units of 2^(i+j), one entry per orientation.
TABLES = {
    (4, 4): 87,
    **{(4, j): factorial(8) // (16 * factorial(8 - j)) for j in range(5, 9)},
    (5, 5): 900,
    (5, 6): 900,
}
TABLES.update({(j, i): c for (i, j), c in TABLES.items() if i != j})


def rank_four(m, n):
    """Numbers of m by n sign matrices of rank four, inside and outside copies."""
    if min(m, n) < 0:
        raise ValueError("negative dimension")
    left = {j: partitions(m, j) for j in range(4, 9)}
    right = {j: partitions(n, j) for j in range(4, 9)}
    copies = other = 0
    for (i, j), coefficient in TABLES.items():
        count = coefficient * left[i] * right[j]
        if min(i, j) == 4:
            copies += count
        else:
            other += count
    return copies << (m + n), other << (m + n)


def copy_ratio(m, n):
    """Exact probability of rank four divided by its copy approximation."""
    if min(m, n) < 5:
        raise ValueError("rank four must be below both dimensions")
    denominator = (partitions(m, 4) << (3 * n)) + (partitions(n, 4) << (3 * m))
    return Fraction(sum(rank_four(m, n)), denominator << (m + n - 4))


def peak(m):
    """Maximizer of the exceptional-column weight B(r) on 1 <= r < m."""
    if m < 5:
        raise ValueError("expected m >= 5")
    lo, hi = 2, m - 1
    while lo < hi:
        r = (lo + hi) // 2
        if (r + 1) * (r * r)**m > 2 * r * (r * r - 1)**m:
            lo = r + 1
        else:
            hi = r
    return lo


def crossing(m):
    """First nonnegative g for which A >= B(j), with j = peak(m)."""
    j = peak(m)
    left = j * (16 * (j - 1))**m
    right = (15 * j)**m << j

    def four_at_least_as_large(g):
        return right * 3**g >= ((m + g) * left) << g

    lo, hi = 0, 1
    while not four_at_least_as_large(hi):
        lo, hi = hi + 1, 2 * hi
    while lo < hi:
        g = (lo + hi) // 2
        if four_at_least_as_large(g):
            hi = g
        else:
            lo = g + 1
    return lo


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("m", type=int, help="short side, at least five")
    parser.add_argument("n", type=int, nargs="?", help="long side, defaults to m")
    parser.add_argument("--switch", action="store_true", help="compare A and B by integers")
    args = parser.parse_args()
    m = args.m
    n = m if args.n is None else args.n
    if not 5 <= m <= n:
        parser.error("expected 5 <= m <= n")
    if args.switch:
        print(f"B peaks at j = {peak(m)}")
        print(f"First g with A >= B(j) is {crossing(m)}")
        print("These are the asymptotic weights. No finite-size guarantee is implied.")
    else:
        ratio = copy_ratio(m, n)
        print(f"{m} x {n}, rank four, probability divided by copy estimate = {float(ratio):.9g}")


if __name__ == "__main__":
    main()
