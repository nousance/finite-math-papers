"""From a zero-one matrix to a graph witnessing simultaneous size bounds.

Read a whitespace-delimited rectangular array of zeros and ones, one row per
line. Repeated rows and columns are identified. A missing zero type is added.
The graph has as many vertices as the rank over the rationals. Allow
--reverse to protect the column count and give the row count the surplus.
"""

from __future__ import annotations

import argparse
from itertools import combinations
import json
import sys

from binary_pairs import Span


def pivots(vectors):
    """Reduce bit vectors over the two-element field, highest column first."""
    basis = {}
    for vector in vectors:
        while vector:
            i = vector.bit_length() - 1
            if i not in basis:
                basis[i] = vector
                break
            vector ^= basis[i]
    return basis


def factor(rows):
    """Return all row and column labels in a rank factorization modulo two."""
    labels = []
    basis = {}
    for row in rows:
        value, label = row, 0
        while value:
            place = value.bit_length() - 1
            if place not in basis:
                code = 1 << len(basis)
                basis[place] = value, code
                label ^= code
                break
            vector, bit = basis[place]
            value ^= vector
            label ^= bit
        labels.append(label)
    columns = set()
    for j in range(max(rows).bit_length()):
        columns.add(sum(bit for vector, bit in basis.values() if vector >> j & 1))
    columns.add(0)
    return labels, sorted(columns), len(basis)


def _bits(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def _mixed(x, pairs):
    return sum(1 << k for k, (i, j) in enumerate(pairs) if x >> i & x >> j & 1)


def quadratic_rows(labels, pairs):
    """Eliminate the linear functions. All monomials used vanish at zero."""
    base = {}
    for x in labels:
        linear, quad = x, _mixed(x, pairs)
        while linear:
            pivot = linear.bit_length() - 1
            if pivot not in base:
                base[pivot] = linear, quad
                break
            a, b = base[pivot]
            linear ^= a
            quad ^= b
        if not linear and quad:
            yield quad


def _reverse(v, width):
    return int(format(v, f"0{width}b")[::-1], 2)


def _carry(X, Y, pairs):
    n = len(pairs)
    left = pivots(quadratic_rows(X, pairs))
    right = pivots(_reverse(row, n) for row in quadratic_rows(Y, pairs))
    x_edges = {pairs[i] for i in left}
    y_edges = {pairs[n - 1 - i] for i in right}
    right_rows = [_reverse(row, n) for row in right.values()]
    rank = len(pivots(
        sum(((u & v).bit_count() % 2) << j for j, v in enumerate(right_rows))
        for u in left.values()
    ))
    return x_edges, y_edges, rank


def graph_witness(ell, m, left, right):
    """Keep cliques on the left and turn all right cliques into stable sets."""
    edges = set(left)
    order = ell
    for i, j in sorted(left & right):
        common = [k for k in range(order)
                  if (min(i, k), max(i, k)) in edges and (min(j, k), max(j, k)) in edges]
        edges.remove((i, j))
        edges.update((k, order) for k in common)
        order += 1
    if order > m or edges & right:
        raise ArithmeticError("insufficient dimension or unremoved common edge")
    # The remaining m-order vertices are isolated.
    return edges


def certificate(matrix, reverse=False):
    """Return the ranks, two standard-pair graphs and the final graph."""
    rows = set()
    width = None
    for row in matrix:
        row = tuple(row)
        if width is None:
            width = len(row)
        if not width or len(row) != width or any(type(bit) is not int or bit not in (0, 1) for bit in row):
            raise ValueError("expected a rectangular zero-one matrix")
        rows.add(sum(bit << i for i, bit in enumerate(row)))
    if not rows:
        raise ValueError("empty matrix")
    rows.add(0)
    rows = sorted(rows)
    X, Y, ell = factor(rows)
    m = len(Span(tuple((row >> i) & 1 for i in range(width)) for row in rows).rows)
    pairs = list(combinations(range(ell), 2))
    left, right, carry = _carry(X, Y, pairs)
    if not len(left & right) <= carry <= m - ell:
        raise ArithmeticError("rank check failed")
    if reverse:
        # Exchange the roles in the construction, then complement the answer.
        edges = set(combinations(range(m), 2)) - graph_witness(ell, m, right, left)
    else:
        edges = graph_witness(ell, m, left, right)
    return {
        "augmented_shape": (len(X), len(Y)),
        "rank_mod_2": ell, "carry_rank": carry, "real_rank": m,
        "left": sorted(left), "right": sorted(right), "shared": sorted(left & right),
        "graph_order": m, "edges": sorted(edges),
    }


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--reverse", action="store_true")
    args = parser.parse_args()
    try:
        report = certificate((map(int, line.split()) for line in sys.stdin if line.strip()), args.reverse)
    except ValueError as exc:
        parser.error(str(exc))
    print(json.dumps(report))
