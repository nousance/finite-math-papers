"""Compare the random-access decoder with the full signed sum over slots."""

from fractions import Fraction
from itertools import combinations, product
from math import prod
from random import Random
import unittest

from quadratic import Quadratic


def direct(matrix, letters, relation, row, col):
    """Literal two-bit formula, with no use of the unique-agreement shortcut."""
    if matrix.prime:
        p = matrix.prime
        letters = [x.numerator * pow(x.denominator, -1, p) % p for x in map(Fraction, letters)]
    anchor = matrix.anchor
    slots = [(x-anchor, -1 if z > 0 else 1) for x, z in zip(letters, relation)
             if x != anchor for _ in range(abs(z))]
    qs = matrix.radices
    scale = prod(qs)**2
    labels = []
    for q in qs:
        scale //= q*q
        x, y = divmod(row//scale % (q*q), q), divmod(col//scale % (q*q), q)
        direction = (x < y) - (x > y) if matrix.alternating else int(x != y)
        labels.append((x[0]-y[0], x[1]-y[1], direction))
    total = 0
    for t, (_, _, direction) in enumerate(labels):
        if not direction:
            continue
        for j, (coefficient, sign) in enumerate(slots):
            bits = []
            for side in (1, -1):
                bit = sign*direction == side
                for i in range(t):
                    du, dv, s = labels[i]
                    z = 2*((t-i-1)*len(slots) + j)
                    plus = (du + z*dv) % qs[i] == 0
                    minus = (du + (z+1)*dv) % qs[i] == 0
                    if not (plus if side == 1 else minus):
                        bit = s == (-1 if plus else 1)
                        break
                bits.append(bit)
            total += coefficient * (bits[0]-bits[1])
    return total if matrix.prime is None else total % matrix.prime


def rank(rows, prime):
    """Small exact rank check over the output field."""
    a = [list(row) for row in rows]
    d = 0
    for j in range(len(a)):
        pivot = next((i for i in range(d, len(a)) if a[i][j]), None)
        if pivot is None:
            continue
        a[pivot], a[d] = a[d], a[pivot]
        for i in range(d+1, len(a)):
            a[i] = [a[d][j]*x - a[i][j]*y for x, y in zip(a[i], a[d])]
            if prime:
                a[i] = [x % prime for x in a[i]]
        d += 1
    return d


class QuadraticTests(unittest.TestCase):
    def check(self, n, letters, relation, prime, indices):
        for alternating in (False, True):
            matrix = Quadratic(n, letters, relation, prime=prime, alternating=alternating)
            for i, j in indices:
                x = matrix.entry(i, j)
                self.assertEqual(x, direct(matrix, letters, relation, i, j))
                if i < j:
                    self.assertIn(x, letters)
                if i == j:
                    self.assertEqual(x, 0)
                reverse = -x if alternating else x
                self.assertEqual(matrix.entry(j, i), reverse % prime if prime else reverse)

    def test_all_entries(self):
        for n, letters, relation, prime in (
            (1, (1, 2), (2, -1), None),
            (8, (0, 1), (1, 0), None),
            (13, (Fraction(1, 3), Fraction(2, 3)), (2, -1), None),
            (32, (0, 1), (-1, 2), 2),
            (41, (1, 3), (-1, 2), 5),
            (100, (1, 3, 4), (1, 1, -1), None),
        ):
            self.check(n, letters, relation, prime, list(product(range(n), repeat=2)))

    def test_two_negative_coefficients(self):
        # Store the two rational coordinates in the basis 1, sqrt(2).
        # Both calls use exactly the same signs, slots and projections.
        parts = [
            Quadratic(196, letters, [-1, -2, 4])
            for letters in [(1, 0, "1/4"), (0, 1, "1/2")]
        ]
        anchor = Fraction(1, 4), Fraction(1, 2)
        self.assertEqual([m.radices for m in parts], [(7, 2)] * 2)
        expected = [anchor, anchor, (1, 0), (0, 1), (1, 0)]
        self.assertEqual([tuple(m.entry(0, j) for m in parts) for j in (1, 4, 5, 145, 173)], expected)
        entries = {tuple(m.entry(i, j) for m in parts) for i, j in combinations(range(196), 2)}
        self.assertEqual(entries, set(expected))

    def test_modular_representatives(self):
        # In F_5 the letters reduce to 1,3. The chosen anchor is 3.
        values = (Fraction(6, 1), Fraction(-4, 2))
        for alternate in (True, False):
            m = Quadratic(40, values, [-1, 2], prime=5, alternating=alternate)
            for i, j in product(range(40), repeat=2):
                self.assertEqual(m.entry(i, j), direct(m, values, [-1, 2], i, j))

    def test_rank(self):
        for n, prime, ranks in ((10, None, (9, 8)), (16, 3, (12, 14))):
            for alternating, expected in enumerate(ranks):
                m = Quadratic(n, [1, 2], [2, -1], prime=prime, alternating=alternating)
                rows = [[m.entry(i, j) for j in range(n)] for i in range(n)]
                self.assertEqual(rank(rows, prime), expected)

    def test_every_slope(self):
        n = (13*11*5*2)**2
        # Force the first pair of affine labels to agree at each possible
        # slope in turn, and vary all the later comparisons.
        rng = Random(55)
        tail = n//13**2
        indices = []
        for z in range(13):
            y = ((-z) % 13)*13 + 1
            for _ in range(50):
                indices.append((rng.randrange(tail), y*tail + rng.randrange(tail)))
        self.check(n, (1, 3, 4), (1, 1, -1), None, indices)

    def test_large_order(self):
        n = 10**200
        self.check(n, (2, 3), (3, -2), None, [(0, n-1), (n-5, n-8), (31, 10**195)])
        self.assertEqual(Quadratic(10**12, [1, 3], [-1, 2], prime=5).rank_cap(), 81218206)
        for size in [2, 9, 10, 360, 10**6, 10**24, n]:
            m = Quadratic(size, [2, 3], [3, -2])
            qs = m.radices
            self.assertLessEqual(size, prod(qs)**2)
            self.assertLess(prod(qs)**2, 4*size)
            for i, q in enumerate(qs):
                self.assertGreaterEqual(q, 2*m.width*(len(qs)-i-1))
            terms = sum(prod(qs[:i])*qs[i]**2*(qs[t]**2 if i < t else 1)
                        for t in range(len(qs)) for i in range(t+1))
            self.assertEqual(m.rank_cap(), min(size, 2*m.width*terms))

    def test_large_multiplicity(self):
        a = 10**100
        m = Quadratic(100, [a, a+1], [a+1, -a])
        self.assertEqual(m.width, a)
        self.assertEqual(m.entry(2, 97), a)

    def test_input(self):
        m = Quadratic(16, ["1/3", "2/3"], [2, -1], prime=5)
        self.assertEqual(m.anchor, 2)
        for i, j in ((-1, 2), (0, m.n)):
            with self.assertRaises(ValueError):
                m.entry(i, j)
        for values, relation, prime in (
            ([], [], None), ([1, 2], [1], None), ([1, 2], [1, 1], 3),
            ([1, 3], [-1, 2], None), ([1, 4], [2, -1], 3),
            (["1/3", "2/3"], [2, -1], 3), ([1, 2], [2, -1], 4),
            ([1, 2], [2, -1], 2**32), ([1, 2], [3, -2], 5),
        ):
            with self.assertRaises(ValueError):
                Quadratic(16, values, relation, prime=prime)
        with self.assertRaises(ValueError):
            Quadratic(0, [1, 2], [2, -1])
        with self.assertRaises(ValueError):
            Quadratic(True, [1, 2], [2, -1])


if __name__ == "__main__":
    unittest.main()
