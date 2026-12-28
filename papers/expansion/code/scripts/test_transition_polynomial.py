"""Check the recurrence against actual block shapes and the stated extremes."""

from fractions import Fraction
from math import factorial
import unittest

from transition_polynomial import from_blocks, profile, transition


class TransitionTests(unittest.TestCase):
    def test_examples(self):
        self.assertEqual(transition(1), {3: 2, 4: 2})
        self.assertEqual(transition(2), {4: 4, 5: 6, 6: 2})
        self.assertEqual(transition(3), {5: Fraction(14, 3), 6: 10, 7: Fraction(19, 3), 8: 1})

    def test_block_enumeration(self):
        for d in range(1, 25):
            with self.subTest(d=d):
                self.assertEqual(transition(d), from_blocks(d))

    def test_degree_range_and_integrality(self):
        for d in [1, 2, 3, 10, 50, 100]:
            p = transition(d)
            self.assertEqual(set(p), set(range(d+2, 2*d+3)))
            self.assertEqual(p[d+2], Fraction(2**(d+1) * (2**d - 1), factorial(d+1)))
            self.assertEqual(p[2*d+2], Fraction(2, factorial(d-1)))
            for s, a in p.items():
                self.assertGreater(a, 0)
                self.assertEqual((a * factorial(s)).denominator, 1)

    def test_limit(self):
        self.assertEqual(profile(2, 1), 12)
        self.assertEqual(profile(2, Fraction(1, 2)), Fraction(15, 8))
        with self.assertRaises(ValueError):
            transition(0)
        for bad in (0, -1, 0.25):
            with self.assertRaises(ValueError):
                profile(1, bad)


if __name__ == "__main__":
    unittest.main()
