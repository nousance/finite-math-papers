"""Exact rank counts on regular binary tables with and without a prescribed diagonal.

Enumerate column multisets rather than labelled tables. This is a small-size
calculation. The subset recurrence for an orbit costs O(n m 2^m) operations.
"""

from __future__ import annotations

import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations
from math import factorial, perm, prod
from typing import NamedTuple

from regular import signatures


class Counts(NamedTuple):
    total: int
    diagonal: int


def orbits(m: int, n: int, d: int):
    """Yield one tuple of columns for each orbit. A column lists its ones."""
    if not (2 <= m <= n and 0 < d < n and m * d % n == 0):
        raise ValueError("require 2 <= m <= n, 0 < d < n and integral margins")
    columns = list(combinations(range(m), m * d // n))

    def visit(left, start, demands):
        if not left:
            yield ()
            return
        for index in range(start, len(columns)):
            col = columns[index]
            remaining = tuple(x - (i in col) for i, x in enumerate(demands))
            if min(remaining) >= 0 and max(remaining) < left:
                for tail in visit(left - 1, index, remaining):
                    yield (col,) + tail

    yield from visit(n, 0, (d,) * m)


def injections(cols, m: int) -> int:
    """Count injections of the rows into distinct incident column positions."""
    ways = [1] + [0] * ((1 << m) - 1)
    for col in cols:
        next_ways = ways.copy()  # Skip this column.
        for used, value in enumerate(ways):
            if value:
                for i in col:
                    if not (used >> i) & 1:
                        next_ways[used | (1 << i)] += value
        ways = next_ways
    return ways[-1]


def orbit_counts(cols, m: int) -> Counts:
    """Labelled tables in the orbit and those with ones on the first diagonal."""
    n = len(cols)
    copies = prod(factorial(size) for size in Counter(cols).values())
    count, remainder = divmod(injections(cols, m) * factorial(n - m), copies)
    if remainder:
        raise ArithmeticError("nonintegral orbit count")
    return Counts(factorial(n) // copies, count)


def rank_counts(m: int, n: int, d: int) -> dict[int, Counts]:
    """Both counts by real rank, using rational elimination on a representative."""
    totals = Counter()
    marked = Counter()
    for cols in orbits(m, n, d):
        counts = orbit_counts(cols, m)
        distinct = [tuple(int(i in col) for i in range(m)) for col in sorted(set(cols))]
        rank, _ = signatures(distinct)
        totals[rank] += counts.total
        marked[rank] += counts.diagonal
    return {rank: Counts(totals[rank], marked[rank]) for rank in sorted(totals)}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rows", type=int)
    parser.add_argument("columns", type=int)
    parser.add_argument("degree", type=int, help="ones per row in the original table")
    parser.add_argument("--zeros", action="store_true", help="prescribe zeros instead of ones")
    args = parser.parse_args()
    m, n, d = args.rows, args.columns, args.degree
    try:
        results = rank_counts(m, n, n - d if args.zeros else d)
    except ValueError as error:
        parser.error(str(error))
    total = sum(x.total for x in results.values())
    diagonal = sum(x.diagonal for x in results.values())
    print(f"tables {total}  prescribed {diagonal}  injections per table {perm(n, m)} possible")
    print("rank  tables  prescribed  probability multiplier")
    for rank, (count, marked) in results.items():
        factor = Fraction(marked * total, count * diagonal)
        print(f"{rank}  {count}  {marked}  {factor}")


if __name__ == "__main__":
    main()
