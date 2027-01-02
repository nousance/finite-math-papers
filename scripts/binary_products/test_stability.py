"""Finite checks for Paper 5, Appendices B.7–B.12.

Run with python3 test_stability.py. All ranks and inequalities here are exact.
The small tables exercise the constructions below the analytical cutoffs.
"""

from fractions import Fraction
from itertools import product
import unittest

from binary_pairs import Span
from complete_table import decode, encode


def exceptional_table(s, n, j):
    """Rows of N_j(s,n) and its column vectors before omitting a constrained bit."""
    columns = [
        (i, z)
        for i in range(s)
        for z in product((-1, 1), repeat=n + 1)
        if sum(z[:j]) == 4 - j
    ]
    rows = [
        tuple(word[i] for i, _ in columns)
        for word in product((-1, 1), repeat=s)
        if word[0] == 1
    ]
    rows.extend(tuple(z[h] for _, z in columns) for h in range(n + 1))
    points = [tuple(int(i == h) for h in range(s)) + z for i, z in columns]
    return rows, points


class StabilityTest(unittest.TestCase):
    def test_exceptional_tables(self):
        for s, n, j in product(range(3, 6), range(2, 5), (3, 4)):
            if n < j - 1:
                continue
            with self.subTest(s=s, n=n, j=j):
                rows, points = exceptional_table(s, n, j)
                self.assertEqual(len(rows), 2**(s - 1) + n + 1)
                self.assertEqual(len(points), 3 * s * 2**(n - 2))
                self.assertEqual(Span(rows).dim(), s + n)
                self.assertEqual(Span(rows[-n - 1:]).dim(), n + int(j == 3))
                for side in (rows, list(zip(*rows, strict=True))):
                    types = {tuple(x * v[0] for x in v) for v in side}
                    self.assertEqual(len(types), len(side))

                # The first row is positive. Orient on the first column and
                # try adding binary types on both sides in the same rank.
                binary = [[int(x != row[0]) for x in row] for row in rows]
                self.assertEqual(Span(binary).dim(), s + n - 1)
                completed = decode(encode(binary))
                self.assertEqual((len(completed), len(completed[0])), (len(rows), len(points)))

                # For each possible constrained pivot the rank of a level
                # set is invariant under orienting its points on the pivot.
                for pivot in rows[-n - 1:][:j]:
                    facets = []
                    for row in rows:
                        if row == pivot:
                            continue
                        levels = [
                            Span(
                                x for x, a, b in zip(points, pivot, row, strict=True)
                                if a * b == sign
                            ).dim()
                            for sign in (-1, 1)
                        ]
                        self.assertEqual(max(levels), s + n - 1)
                        facets.append(levels.count(s + n - 1))
                    self.assertEqual(facets.count(1), 3)
                    self.assertEqual(sum(facets), 2**s + 2 * n - 3)

    def test_large_product_bounds(self):
        # near_equality.py checks the estimates leading to these constants.
        for s in range(32, 513):
            eta, loss = Fraction(1, 64 * s), Fraction(1, 50)
            self.assertLess(Fraction(3, 4) * (s + 2) + loss, Fraction(5 * s, 6))
            self.assertLess(Fraction(9, 16) * (s + 2) + loss, Fraction(3 * s, 4))
            self.assertLess(8 * s**2, 2**(s - 1))
            self.assertLess(2**(s - 2) + 2 * s * (s - 1), 2**(s - 1))
            # Paired tests at positive levels and at level zero.
            slots = Fraction(5, 8) + eta
            self.assertLess(slots * (s + 5), Fraction(3 * s, 4))
            self.assertLess(slots * (s + 3), Fraction(3, 4) * (s - Fraction(1, 2)))
            # Vacancies in G.1 and the dependent case of G.3, at rank s.
            cutoff = Fraction(3, 4) * (s - Fraction(3, 2))
            self.assertGreater(cutoff - loss, Fraction(7 * s, 10))
            self.assertGreater(cutoff - loss, Fraction(3, 4) * (s - 2))
            beta = (cutoff - loss) * Fraction(4, 3)
            self.assertGreater(beta - 1, Fraction(7 * s, 10))
            losses = [int((s + 1 - n - beta) * 2**n) for n in (1, 2)]
            self.assertEqual(losses, [3, 2])
            self.assertLess(s + 1 - 3 - beta, 0)
            self.assertLess((16 * (s + 1))**10, 5**10 * 2**(4 * s))
            self.assertLess(Fraction(3, 4) * (s + 1) + loss, s - 3)

    def test_strict_size_tests(self):
        for s in range(32, 513):
            h = 2**(s - 1)
            for k in range(1, s - 1):
                limit = (s + 1) * 2**(k - 1)
                ordinary = h + k
                # Level k for polytopes has twice the table threshold.
                vertices = 3 * s * 2**(k - 1)
                facets = 2 * ordinary - 1
                self.assertEqual(min(vertices, facets) > 2 * limit, ordinary > limit)
                if k >= 2:
                    width = 3 * s * 2**(k - 2)
                    self.assertNotEqual(width, ordinary + 1)
                    if ordinary > limit:
                        self.assertGreater(min(width, ordinary + 1), limit)
                if limit**2 < s * ordinary * 2**k:
                    # The squared necessary test gives gamma < 1/2.
                    self.assertLess(limit, 2**s)


if __name__ == "__main__":
    unittest.main()
