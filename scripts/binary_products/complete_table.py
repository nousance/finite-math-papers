"""Complete a binary matrix and encode the result as in Paper 5, Section 12.

Default input is a rectangular whitespace-separated table on standard input.
The output represents a completion up to row and column order. The choice of
which side to enlarge first matters. With --decode, read that JSON and write
the entire reconstructed table. Time and output can be exponential in rank.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
from itertools import product
import json
from math import lcm
import sys

from binary_pairs import Span


def _binary(rows):
    if not rows or not rows[0]:
        raise ValueError("expected a nonempty table")
    if any(len(row) != len(rows[0]) for row in rows):
        raise ValueError("unequal row lengths")
    if any(type(x) is not int or x not in (0, 1) for row in rows for x in row):
        raise ValueError("expected zero or one")


def _basis(rows):
    space = Span()
    return [i for i, row in enumerate(rows) if space.add(row)]


def _project(rows, positions):
    return {tuple(row[i] for i in positions) for row in rows}


def _inverse(matrix):
    """Return D M^{-1}, D using a positive common denominator."""
    d = len(matrix)
    rows = [
        list(map(Fraction, row)) + [Fraction(i == j) for j in range(d)]
        for i, row in enumerate(matrix)
    ]
    for j in range(d):
        pivot = next((i for i in range(j, d) if rows[i][j]), None)
        if pivot is None:
            raise ValueError("singular pivot matrix")
        rows[pivot], rows[j] = rows[j], rows[pivot]
        base = [v / rows[j][j] for v in rows[j]]
        rows[j] = base
        for i, row in enumerate(rows):
            if i != j and row[j]:
                rows[i] = [v - row[j] * b for v, b in zip(row, base, strict=True)]
    denominator = lcm(*(v.denominator for row in rows for v in row[d:]))
    return [
        tuple(int(denominator * v) for v in row[d:])
        for row in rows
    ], denominator


def _dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def _times(x, rows):
    return tuple(_dot(x, col) for col in zip(*rows, strict=True))


def _allowed(rows, d, denominator):
    return [
        word for word in product((0, 1), repeat=d)
        if all(_dot(row, word) in (0, denominator) for row in rows)
    ]


class IntegerSpan:
    """Integer row operations maintain a triangular basis over the integers."""

    def __init__(self, generators):
        self.basis = {}
        for generator in generators:
            self.add(generator)

    def add(self, word):
        """Insert via the Euclidean algorithm. Discard only zero rows."""
        row = tuple(word)
        for i in range(len(row)):
            while row[i]:
                if row[i] < 0:
                    row = tuple(-v for v in row)
                if i not in self.basis:
                    self.basis[i] = row
                    return
                old = self.basis[i]
                q = old[i] // row[i]
                self.basis[i] = row
                row = tuple(a - q * b for a, b in zip(old, row, strict=True))

    def __contains__(self, word):
        row = tuple(word)
        for i in range(len(row)):
            if not row[i]:
                continue
            if i not in self.basis:
                return False
            base = self.basis[i]
            q, r = divmod(row[i], base[i])
            if r:
                return False
            row = tuple(a - q * b for a, b in zip(row, base, strict=True))
        return True


def _upper(v):
    return tuple(a * b for i, a in enumerate(v) for b in v[i:])


def _gram(words, d):
    space = Span()
    total = [0] * (d * (d + 1) // 2)
    for word in words:
        row = _upper(word)
        if space.add(row):
            total = [a + b for a, b in zip(total, row, strict=True)]
    return total


def _sum_test(row, upper, denominator):
    """D² times the quadratic test for z = row / D."""
    return _dot(upper, (
        x * (x - denominator) if i == j else 2 * x * row[j]
        for i, x in enumerate(row)
        for j in range(i, len(row))
    ))


def encode(table):
    """Grow the column set first, then return a description of the completion."""
    _binary(table)
    basis = [table[i] for i in _basis(table)]
    d = len(basis)
    if not d:
        return {"generators": [], "upper": []}
    cols = _basis(zip(*basis, strict=True))
    labels = _project(table, cols)
    pivot = [tuple(row[j] for j in cols) for row in basis]
    inverse, denominator = _inverse(pivot)
    right = _allowed([_times(x, inverse) for x in labels], d, denominator)
    left = _allowed([tuple(_dot(t, y) for t in inverse) for y in right], d, denominator)

    lattice = IntegerSpan(pivot)
    generators = list(pivot)
    for x in left:
        if x not in lattice:
            lattice.add(x)
            generators.append(x)
    return {"generators": list(map(list, generators)), "upper": _gram(right, d)}


def decode(description):
    """Recover an encoded table. Verify that both label sets are saturated."""
    if not isinstance(description, dict) or set(description) != {"generators", "upper"}:
        raise ValueError("expected generators and upper")
    generators, upper = description["generators"], description["upper"]
    if not isinstance(generators, list) or not isinstance(upper, list):
        raise ValueError("expected two lists")
    if not generators and not upper:
        return [[0]]
    if any(not isinstance(row, list) for row in generators):
        raise ValueError("expected generator rows")
    _binary(generators)
    d = len(generators[0])
    p = d * (d + 1) // 2
    if len(generators) < d or len(upper) != p:
        raise ValueError("inconsistent dimensions")
    if any(type(i) is not int or not 0 <= i <= p for i in upper):
        raise ValueError("invalid entry in the upper triangle")
    matrix = generators[:d]
    inverse, denominator = _inverse(matrix)
    lattice = IntegerSpan(generators)
    left = {}
    for x in product((0, 1), repeat=d):
        if x in lattice:
            v = _times(x, inverse)
            if not _sum_test(v, upper, denominator):
                left[x] = v
    if not all(tuple(g) in left for g in generators):
        raise ValueError("the quadratic test rejected a generator")
    right = _allowed(left.values(), d, denominator)
    if not set(zip(*matrix, strict=True)).issubset(right):
        raise ValueError("inconsistent pivot columns")
    if _gram(right, d) != upper:
        raise ValueError("unexpected moment for this encoding order")
    dual = [tuple(_dot(t, y) for t in inverse) for y in right]
    if set(_allowed(dual, d, denominator)) != set(left):
        raise ValueError("the row set is incomplete")
    return [[_dot(row, y) // denominator for y in right] for row in left.values()]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--decode", action="store_true", help="read a description and emit rows")
    args = parser.parse_args()
    try:
        if args.decode:
            for row in decode(json.load(sys.stdin)):
                print(*row)
        else:
            rows = [list(map(int, line.split())) for line in sys.stdin if line.strip()]
            print(json.dumps(encode(rows)))
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
