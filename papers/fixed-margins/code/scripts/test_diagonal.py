"""Finite counting and moment identities for the diagonal companion."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from math import perm
import unittest

from diagonal import injections, orbit_counts, orbits, rank_counts
from test_grid import pivots
from test_regular import enumerate_tables


def check_triples(test, cols, m):
    """Identity in Section 3 with the rows scaled by m to clear denominators."""
    e, n = len(cols[0]), len(cols)
    w = [[m * int(i in col) - e for col in cols] for i in range(m)]
    a = [[sum(x * y for x, y in zip(r, t)) for t in w] for r in w]
    y = sum(x * x for r in a for x in r)
    # s and s0 are scaled by m^2. Y, Y0 and each triple are scaled by m^4.
    s, s0 = e * (m - e), e**2 + (m - e) ** 2
    expected = (m - 1) * y - m**2 * n * s * (n * s + m * s - s0)
    actual = 0
    for i, j in combinations(range(m), 2):
        discordant = [t for t in range(n) if w[i][t] != w[j][t]]
        for k in range(m):
            if k != i and k != j:
                actual += (a[i][k] - a[j][k]) ** 2
                actual -= m**2 * sum(w[k][t] ** 2 for t in discordant)
    test.assertEqual(actual, expected)
    d = n * e // m
    mean = Fraction(d * (e - 1), m - 1)
    spread = sum(
        (sum(i in col and j in col for col in cols) - mean) ** 2
        for i, j in combinations(range(m), 2)
    )
    test.assertEqual(y - Fraction((m * n * s) ** 2, m - 1), 2 * m**4 * spread)


class DiagonalTests(unittest.TestCase):
    def test_direct_table_count(self):
        for m, n, d in ((2, 6, 3), (3, 6, 2), (3, 6, 4), (4, 4, 2), (5, 5, 2)):
            counts = Counter()
            prescribed = Counter()
            for x in enumerate_tables(m, n, d):
                # Prime greater than the Hadamard bound for these minors.
                rank = len(pivots(x, m, n, 1009)[0])
                counts[rank] += 1
                if all(row[i] for i, row in enumerate(x)):
                    prescribed[rank] += 1
            self.assertEqual(
                rank_counts(m, n, d), {r: (number, prescribed[r]) for r, number in counts.items()}
            )

    def test_orbits(self):
        for m, n, d in ((4, 8, 4), (5, 5, 2), (5, 5, 3), (6, 6, 2), (6, 6, 3)):
            e = m * d // n
            for cols in orbits(m, n, d):
                count = sum(
                    all(i in cols[j] for i, j in enumerate(order))
                    for order in permutations(range(n), m)
                )
                self.assertEqual(injections(cols, m), count)
                total, assigned = orbit_counts(cols, m)
                self.assertEqual(assigned * perm(n, m), total * count)
                self.assertLessEqual(count**d, perm(d, e) ** n)
                supports = {frozenset(j for j, c in enumerate(cols) if i in c) for i in range(m)}
                disjoint = all(a.isdisjoint(b) for a, b in combinations(supports, 2))
                self.assertEqual(count**d == perm(d, e) ** n, disjoint)
                check_triples(self, cols, m)

    def test_examples(self):
        square = rank_counts(6, 6, 3)
        self.assertEqual(square[2], (200, 10))
        self.assertEqual(square[5], (129600, 3240))
        self.assertEqual(sum(x.total for x in square.values()), 297200)
        self.assertEqual(sum(x.diagonal for x in square.values()), 7570)
        rectangle = rank_counts(6, 8, 4)
        self.assertEqual(sum(x.total for x in rectangle.values()), 60871300)
        self.assertEqual(sum(x.diagonal for x in rectangle.values()), 1380680)
        self.assertEqual(rectangle[5], (28728000, 653040))

    def test_repeated_binary_design(self):
        for k, reps in ((2, 1), (3, 1), (3, 3)):
            m = 2**k - 1
            cols = [
                tuple(i - 1 for i in range(1, m + 1) if (i & j).bit_count() % 2)
                for j in range(1, m + 1)
            ] * reps
            self.assertEqual(set(map(len, cols)), {(m + 1) // 2})
            for i, j in combinations(range(m), 2):
                self.assertEqual(sum(i in c and j in c for c in cols), reps * (m + 1) // 4)
            check_triples(self, cols, m)

    def test_bad_dimensions(self):
        for args in ((3, 4, 1), (3, 2, 1), (4, 8, 0), (4, 8, 8)):
            with self.assertRaises(ValueError):
                rank_counts(*args)


if __name__ == "__main__":
    unittest.main()
