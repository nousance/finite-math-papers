"""Find a principal block of minimum rational rank in a small symmetric binary matrix.

The order is n - floor(t/2). The input's rank is the default t. This search
is exhaustive, with up to binom(n, floor(t/2)) rank computations.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from itertools import combinations
from math import gcd


@dataclass(frozen=True)
class Block:
    """Indices are zero-based. The pivot is a nonsingular principal subblock."""
    indices: tuple[int, ...]
    pivot: tuple[int, ...]

    @property
    def rank(self):
        return len(self.pivot)


def independent_rows(rows):
    """Return the original indices of a row basis by fraction-free elimination."""
    basis = {}
    indices = []
    for index, row in enumerate(rows):
        v = list(row)
        for i in range(len(v)):
            if not v[i]:
                continue
            if i not in basis:
                basis[i] = v
                indices.append(index)
                break
            w = basis[i]
            v = [w[i]*a - v[i]*b for a, b in zip(v, w, strict=True)]
            common = gcd(*v)
            if common > 1:
                v = [x // common for x in v]
    return tuple(indices)


def principal(matrix, indices):
    return tuple(tuple(matrix[i][j] for j in indices) for i in indices)


def minimum_block(matrix, t=None):
    """Use symmetry to return a principal pivot certifying the attained rank."""
    n = len(matrix)
    if not n or any(len(row) != n for row in matrix):
        raise ValueError("expected a nonempty square matrix")
    if any(x not in (0, 1) or not isinstance(x, int) for row in matrix for x in row):
        raise ValueError("entries must be integer bits")
    if any(matrix[i][j] != matrix[j][i] for i, j in combinations(range(n), 2)):
        raise ValueError("expected a symmetric matrix")
    actual = len(independent_rows(matrix))
    t = actual if t is None else t
    if not isinstance(t, int) or not actual <= t <= n:
        raise ValueError(f"t must be an integer between the rank {actual} and {n}")
    best = None
    for indices in combinations(range(n), n - t//2):
        basis = independent_rows(principal(matrix, indices))
        if best is None or len(basis) < best.rank:
            best = Block(indices, tuple(indices[i] for i in basis))
            if best.rank == 0:
                break
    return best


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("rows", nargs="+", help="one argument per row, e.g. 011 100 100")
    parser.add_argument("--t", type=int, help="rank threshold for cumulative rank")
    args = parser.parse_args()
    try:
        matrix = tuple(tuple(map(int, row)) for row in args.rows)
        block = minimum_block(matrix, args.t)
    except ValueError as error:
        parser.error(str(error))
    print("matrix rank", len(independent_rows(matrix)))
    print("minimum block rank", block.rank)
    print("block indices (one-based)", *(i+1 for i in block.indices))
    print("pivot indices (one-based)", *(i+1 for i in block.pivot))


if __name__ == "__main__":
    main()
