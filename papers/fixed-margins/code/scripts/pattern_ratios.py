"""Exact label probabilities for a bipartite error graph (Paper 8).

Supply rows of the error graph as bit strings, one argument per row. A one
requires a zero scalar product. This evaluates P(G; R,C) and its orientations,
without testing whether a graph is realizable at a given order. For small
graphs only: subset enumeration takes exponential time and space.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
from functools import cache
import json
from math import perm


def _probability(neighbors: tuple[int, ...], radius: int) -> Fraction:
    """Uniform labels from the simplex on this side, the cube on the other."""
    masks = tuple(x for x in neighbors if x)  # Isolated vertices are free.
    full = (1 << len(masks)) - 1

    @cache
    def neighborhood(group: int) -> int:
        if not group:
            return 0
        first = group & -group
        return masks[first.bit_length() - 1] | neighborhood(group ^ first)

    @cache
    def partitions(vertices: int, k: int) -> Fraction:
        # k unordered, nonempty blocks for k distinct nonzero letters.
        # Unassigned vertices get zero. Each block forbids one coordinate
        # independently in each neighboring cube letter.
        if not k:
            return Fraction(1)
        if vertices.bit_count() < k:
            return Fraction(0)
        first = vertices & -vertices
        rest = vertices ^ first
        answer = partitions(rest, k)
        subset = rest
        while True:
            blocked = neighborhood(first | subset).bit_count()
            answer += partitions(rest ^ subset, k - 1) / (1 << blocked)
            if not subset:
                return answer
            subset = (subset - 1) & rest

    try:
        choices = sum(
            perm(radius, k) * partitions(full, k)
            for k in range(min(radius, len(masks)) + 1)
        )
        return choices / (radius + 1) ** len(masks)
    finally:
        partitions.cache_clear()
        neighborhood.cache_clear()


def _marked(indices, size: int) -> frozenset[int]:
    marked = frozenset(indices)
    if any(type(i) is not int or not 0 <= i < size for i in marked):
        raise ValueError("marked vertex out of range")
    return marked


def probabilities(rows, radius: int, *, marked_rows=(), marked_columns=()) -> dict[str, Fraction]:
    """Return both orientations and their average. Marks require zero labels."""
    if type(radius) is not int or radius < 1:
        raise ValueError("radius must be a positive integer")
    rows = tuple(rows)
    if not rows or any(not isinstance(row, str) or not row or set(row) - {"0", "1"}
                       or len(row) != len(rows[0]) for row in rows):
        raise ValueError("expected a nonempty rectangle of bit strings")
    m, n = len(rows), len(rows[0])
    left = _marked(marked_rows, m)
    right = _marked(marked_columns, n)
    row_masks = [0] * m
    col_masks = [0] * n
    for i, row in enumerate(rows):
        if i in left:
            continue
        for j, bit in enumerate(row):
            if j not in right and bit == "1":
                row_masks[i] |= 1 << j
                col_masks[j] |= 1 << i

    def orientation(masks, a, b):
        answer = _probability(tuple(masks), radius)
        return answer / ((radius + 1) ** a * 2 ** (radius * b))

    row = orientation(row_masks, len(left), len(right))
    col = orientation(col_masks, len(right), len(left))
    return {"simplex_on_rows": row, "simplex_on_columns": col, "mean": (row + col) / 2}


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("radius", type=int)
    parser.add_argument("rows", nargs="+", help="incidence bit strings of the error graph")
    parser.add_argument("--mark-row", type=int, action="append", default=[], help="zero-based")
    parser.add_argument("--mark-column", type=int, action="append", default=[], help="zero-based")
    args = parser.parse_args()
    try:
        answers = probabilities(
            args.rows, args.radius, marked_rows=args.mark_row, marked_columns=args.mark_column,
        )
        print(json.dumps({key: str(value) for key, value in answers.items()}, indent=2))
    except ValueError as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
