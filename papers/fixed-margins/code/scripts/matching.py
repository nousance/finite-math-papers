"""Exact first moment of the number of signed row matchings in a regular table."""

import argparse
from fractions import Fraction
from math import comb, exp, factorial, log, log1p

from pairs import completions


def matching_counts(m: int, n: int, d: int, k: int):
    """Return (number of tables, incidence counts by number of equal pairs).

    An incidence is a table together with one signed matching of k disjoint pairs.
    """
    if not (2 <= m <= n and 0 < d < n and m * d % n == 0 and 1 <= 2 * k <= m):
        raise ValueError("require integral margins, 2 <= m <= n, 0 < d < n and 1 <= k <= m/2")
    c = m * d // n
    every = completions(m, ((c, n),), d)
    matchings = comb(m, 2 * k) * factorial(2 * k) // (2**k * factorial(k))
    counts = {}
    for equal in range(k + 1):
        opposite = k - equal
        if opposite and 2 * d != n:
            continue
        choices = matchings * comb(k, equal) * comb(n, d)**opposite
        rest = completions(m - 2 * opposite, ((c - opposite, n),), d, equal)
        counts[equal] = choices * rest
    return every, counts


def log_leading(m, n, d, k):
    """Natural log of A_k in Theorem 14.1."""
    matchings = comb(m, 2 * k) * factorial(2 * k) // (2**k * factorial(k))
    pair = n / m + log1p(exp(-2 * n / m)) if 2 * d == n else -n / m
    return log(matchings) + k * (pair - log(comb(n, d)))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("m", "n", "d", "k"):
        parser.add_argument(name, type=int)
    args = parser.parse_args()
    values = (args.m, args.n, args.d, args.k)
    try:
        every, counts = matching_counts(*values)
    except ValueError as error:
        parser.error(str(error))
    print(f"tables {every}")
    print(f"incidences by number of equal pairs {counts}")
    mean = Fraction(sum(counts.values()), every)
    print(f"expected number of matchings {mean} ({float(mean):.9g})")
    print(f"log A_k {log_leading(*values):.9g}")
