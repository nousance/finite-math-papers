"""Finite checks behind Sections 4–5 and Appendix A of regular-squares."""

from collections import Counter
from fractions import Fraction as Q
from itertools import combinations, product
from math import gcd, prod
import unittest

from square_window import endpoint_bounds, log_bounds, rounded, surplus_bounds


def prime_powers(n):
    """List p, p^2, ... through the full exponent of each prime divisor."""
    p = 2
    while p * p <= n:
        q = 1
        while n % p == 0:
            q *= p
            yield p, q
            n //= p
        p += 1
    if n > 1:
        yield n, n


class SquareWindowTests(unittest.TestCase):
    def test_constants(self):
        # The sign change and positive derivative are checked by endpoint_bounds.
        density, coefficient = endpoint_bounds()
        self.assertEqual(rounded(density, 9), ("0.154329776", "0.154329777"))
        self.assertEqual(rounded(coefficient, 9), ("0.702235090", "0.702235091"))
        self.assertGreater(coefficient[0], Q(7, 10))
        for p in (Q(1, 10), Q(1, 6), Q(1, 2)):
            self.assertEqual(surplus_bounds(p), surplus_bounds(1-p))
        self.assertLess(surplus_bounds(Q(1, 10))[1], 0)
        self.assertGreater(surplus_bounds(Q(1, 6))[0], 0)

    def test_enclosures(self):
        self.assertEqual(log_bounds(1), (0, 0))
        for x in (Q(1, 6), Q(2, 3), Q(3), Q(12)):
            a, b = log_bounds(x, 8)
            u, v = log_bounds(x)
            self.assertLess(a, u)
            self.assertLess(v, b)
            self.assertEqual(log_bounds(1/x), (-v, -u))
        with self.assertRaises(ValueError):
            log_bounds(0)
        with self.assertRaises(ValueError):
            log_bounds(2, 0)
        # Outward rounding is strict even on exact decimal boundaries.
        self.assertEqual(rounded((Q(1, 5), Q(1, 4)), 2), ("0.19", "0.26"))

    def test_mixed_columns(self):
        for x, y, z in product((0, 1), repeat=3):
            self.assertEqual(2 * (0 < x+y+z < 3), (x != y) + (x != z) + (y != z))

    def test_class_count(self):
        # Before logarithms the sum of class contributions is a product.
        for a in ((0, 4, 18, 28, 48, 108, 324, 432), tuple(2**i - 1 for i in range(12))):
            for i, j in combinations(range(len(a)), 2):
                n = abs(a[i] - a[j])
                others = [x - a[i] for k, x in enumerate(a) if k not in (i, j)]
                self.assertEqual(
                    prod(gcd(n, x) for x in others),
                    prod(p**sum(x % q == 0 for x in others) for p, q in prime_powers(n)),
                )

    def test_lazy_sum(self):
        # Exact integer weights out of 16 for a difference of two Bernoulli(1/4) bits.
        step = (-1, 0, 1)
        weight = {-1: 3, 0: 10, 1: 3}
        for q in range(2, 13):
            for a, b in product(range(q), repeat=2):
                counts = Counter()
                for x, y in product(step, repeat=2):
                    counts[(a*x + b*y) % q] += weight[x] * weight[y]
                for c in range(q):
                    updated = sum(weight[z] * counts[-z*c % q] for z in step)
                    self.assertEqual(updated, 10*counts[0] + 6*counts[c])
                    if updated >= 13*counts[0]:
                        self.assertGreaterEqual(2*counts[c], counts[0])


if __name__ == "__main__":
    unittest.main()
