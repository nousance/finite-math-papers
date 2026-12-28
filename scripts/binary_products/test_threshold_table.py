"""Recover maximal tables, including a small census independent of the theorem."""

from collections import Counter
from itertools import combinations
from random import Random
import sys
import unittest

from binary_pairs import Span, maximal_pairs
from frontier import basic_rows
from threshold_table import Basis, basis, recover, verify, verify_basis


def small_census(m):
    """All maximal shapes up to transpose, parity basis choice and column order.

    Put a row basis of the parity factorization on the first m axes. For
    each set of column labels retain all linear combinations of their bits
    modulo two whose rows also belong to the rational span of the basis
    rows. Try every choice of the required number of additional rows.
    """
    profile = Counter()
    for a, b in sorted(maximal_pairs(m)):
        if a > b:
            continue
        for labels in combinations(range(1, 1 << m), b - 1):
            columns = (0,) + labels
            # Spanning over F2, checked directly by annihilation.
            if any(not any((j & x).bit_count() & 1 for x in labels)
                   for j in range(1, 1 << m)):
                continue
            base = [tuple((x >> i) & 1 for x in columns) for i in range(m)]
            span = Span(base)
            other = [tuple((x & j).bit_count() & 1 for x in columns)
                     for j in range(1 << m) if j.bit_count() > 1]
            allowed = [row for row in other if row in span]
            for addition in combinations(allowed, a - 1 - m):
                rows = [(0,) * b, *base, *addition]
                model = recover(rows)
                if len(model.word) != m or len(basis(rows).columns) != m:
                    raise AssertionError("wrong rank")
                profile[a, b] += 1
    return profile


def reorient(rows, rng):
    """Move the zero row and column to uniformly chosen pivots, then permute."""
    p, q = rng.randrange(len(rows)), rng.randrange(len(rows[0]))
    indices = list(range(len(rows[0])))
    rng.shuffle(indices)
    result = [tuple(row[j] ^ row[q] ^ rows[p][j] ^ rows[p][q] for j in indices) for row in rows]
    rng.shuffle(result)
    return result


def realize(m, a, b):
    return [(0,) * b] + [(0, *row) for row in basic_rows(m, a - 1, b - 1)]


class ModelChecks(unittest.TestCase):
    def test_pivots(self):
        rng = Random(2026)
        for m in range(1, 10):
            for a, b in maximal_pairs(m):
                rows = realize(m, a, b)
                for _ in range(3):
                    table = reorient(rows, rng)
                    model = recover(table)
                    self.assertEqual(len(model.word), m)
                    self.assertEqual(verify_basis(table, basis(table)), m)

    def test_small_census(self):
        for m in (1, 2, 3):
            self.assertEqual(set(small_census(m)), {(a, b) for a, b in maximal_pairs(m) if a <= b})

    def test_integral_basis(self):
        empty = basis([[0]])
        self.assertEqual(empty, Basis((), (), ()))
        rows = [(0, 0, 0, 0), (0, 1, 1, 0), (0, 1, 0, 1)]
        result = basis(rows)
        self.assertEqual(result, Basis((2, 1), (3, 1), ((0, 0, -1, 1), (0, 1, 1, 0))))
        for bad in (
            result._replace(rows=(1, 2)),
            result._replace(rows=(2, 2)),
            result._replace(columns=(-1, 1)),
            result._replace(columns=(3, True)),
            result._replace(coefficients=((0, 0, 0, 1), (0, 1, 1, 0))),
            result._replace(coefficients=((0, 0, -1.0, 1), (0, 1, 1, 0))),
            empty,
        ):
            with self.assertRaises(ValueError):
                verify_basis(rows, bad)

    def test_rank_vs_maximality(self):
        self.assertEqual(verify_basis([[1]], Basis((0,), (0,), ((1,),))), 1)
        # One missing column leaves a valid rank witness but loses maximality.
        rows = [(0, 0, 0), (0, 1, 0), (0, 0, 1)]
        self.assertEqual(verify_basis(rows, Basis((1, 2), (1, 2), tuple(rows[1:]))), 2)
        with self.assertRaises(ValueError):
            basis(rows)

    def test_reject(self):
        rows = realize(4, 9, 8)
        model = recover(rows)
        for bad in (model._replace(word="IUU"), model._replace(cliques=(0,) * 9),
                    model._replace(row_flips=tuple(1 - i for i in model.row_flips)),
                    model._replace(stable=(100, *model.stable[1:]))):
            with self.assertRaises(ValueError):
                verify(rows, bad)
        for bad in ([], [[2]], [[1]], [[0], [0]], [[0, 0], [1]],
                    [(0, 0, 0, 0), (0, 1, 1, 0), (0, 1, 0, 1), (0, 0, 1, 1)]):
            for check in (recover, basis):
                with self.assertRaises(ValueError):
                    check(bad)


if __name__ == "__main__":
    if sys.argv[1:] == ["--census"]:
        for rank in range(1, 5):
            print(rank, sorted(small_census(rank).items()))
    else:
        unittest.main()
