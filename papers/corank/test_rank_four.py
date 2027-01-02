"""Independent enumeration checks for the rank-four formula and profile weights."""

from fractions import Fraction
from itertools import combinations, product
from math import factorial
from unittest import TestCase, main

from rank_four import TABLES, copy_ratio, crossing, peak, rank_four


def extend(basis, vector):
    """Fraction-free elimination over the rationals, with at most four pivots."""
    for pivot, v in basis:
        if vector[pivot]:
            vector = tuple(v[pivot] * a - vector[pivot] * b for a, b in zip(vector, v))
    for i, x in enumerate(vector):
        if x:
            return basis + ((i, vector),)
    return basis


def echelon(vectors):
    basis = ()
    for v in vectors:
        basis = extend(basis, v)
    return basis


def reduced_counts(height):
    """Enumerate the actual unordered sets of projective columns by their bases."""
    words = tuple((1, *v) for v in product((-1, 1), repeat=height - 1))
    sets = {j: set() for j in range(height, 9)}
    for basis in combinations(words, 4):
        # Two rows parallel on a basis are parallel on its span.
        if len({tuple(v[0] * x for x in v) for v in zip(*basis)}) < height:
            continue
        rows = echelon(basis)
        if len(rows) != 4:
            continue
        extras = [v for v in words if v not in basis and extend(rows, v) == rows]
        for j in range(height, len(extras) + 5):
            for extra in combinations(extras, j - 4):
                sets[j].add(frozenset(basis + extra))
    # Ordering and signing the columns gives j! 2^j choices.
    return {
        (height, j): Fraction(len(values) * factorial(j), 2**height)
        for j, values in sets.items() if values
    }


class RankFour(TestCase):
    def test_reduced_cores(self):
        # Five distinct rows spanning rank four already bound the other
        # dimension by six, checked here by enumerating all their bases.
        for i in range(4, 7):
            actual = reduced_counts(i)
            self.assertEqual(actual, {k: c for k, c in TABLES.items() if k[0] == i <= k[1]})
            if i == 5:
                self.assertEqual(max(j for _, j in actual), 6)

    def test_all_bit_rectangles(self):
        # One less row and column after normalizing line signs.
        for m, n in [(3, 3), (3, 4), (4, 3), (3, 5), (4, 4)]:
            rows = list(product((0, 1), repeat=n))
            expected = sum(len(echelon(matrix)) == 3 for matrix in product(rows, repeat=m))
            self.assertEqual(sum(rank_four(m + 1, n + 1)), expected << (m + n + 1))

    def test_symmetry_and_counts(self):
        self.assertEqual(rank_four(3, 10), (0, 0))
        self.assertEqual(rank_four(4, 4), (22272, 0))
        self.assertEqual(rank_four(5, 5)[1], 900 << 10)
        for m, n in [(4, 20), (5, 7), (6, 15), (8, 100)]:
            self.assertEqual(rank_four(m, n), rank_four(n, m))

    def test_reported_ratios(self):
        for n, rounded in [(20, 1968), (30, 1567), (40, 1302), (60, 1083), (100, 1006)]:
            self.assertEqual(round(1000 * copy_ratio(n, n)), rounded)

    def test_weights(self):
        # Compute the individual weights directly, without adjacent comparisons.
        for m in [*range(5, 42), 100, 346, 347, 348, 349, 500, 1000, 2000]:
            weights = [
                Fraction(4 * m * r, 2**r) * Fraction(r - 1, r)**m
                for r in range(1, m)
            ]
            j = peak(m)
            self.assertEqual(j, weights.index(max(weights)) + 1)
            g = crossing(m)
            for gap in {max(0, g - 1), g, g + 1}:
                four = 4 * Fraction(15, 16)**m * Fraction(3, 4)**gap
                column = weights[j - 1] * Fraction(m + gap, m << gap)
                self.assertEqual(four >= column, gap >= g)

    def test_domains(self):
        for f, args in [(rank_four, (-1, 7)), (copy_ratio, (9, 3)), (peak, (4,)), (crossing, (1,))]:
            with self.assertRaises(ValueError):
                f(*args)


if __name__ == "__main__":
    main()
