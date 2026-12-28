"""Check Paper 7's prefix count against direct enumeration, including forced signs."""

from itertools import product
from math import comb
from random import Random
import unittest

from prefix import count
from threshold import Test


def brute(weights, target, rows):
    return sum(
        all(row.offset + sum(c * x[i] for i, c in row.terms) in (0, row.target)
            for row in rows)
        and all(sum(w[j] * b for b, w in zip(x, weights)) == t
                for j, t in enumerate(target))
        for x in product((0, 1), repeat=len(weights))
    )


class PrefixTests(unittest.TestCase):
    def test_one_label_opposite_values(self):
        # y + x0 - x1 in {0,1}; y = 1. Exactly one of the two odd settings works.
        row = Test.dense([0, 1, -1, 1, 1])
        r = count([(0,), (0,), (1,)], (1,), 2, [row], 0, 1)
        self.assertEqual((r.lower, r.upper, r.cosets, r.marked_bits), (3, 3, 2, 0))

    def test_larger_span_includes_a_heavier_setting(self):
        rows = [Test(0, ((i, 1), (i + 2, 1))) for i in (0, 1)]
        r = count([()] * 4, (), 2, rows, 0, 1)
        # 00, 01 and 10 have at most one forced bit; their span includes 11.
        self.assertEqual((r.retained_settings, r.lower, r.upper), (4, 9, 9))

    def test_omitted_and_marked_weights(self):
        rows = [Test(0, ((0, 1), (2, 1))), Test(0, ((1, 1), (3, 1))),
                Test(0, ((1, 1), (4, 1)))]
        r = count([()] * 5, (), 2, rows, 1, 1)
        self.assertEqual((r.lower, r.upper, r.marked_bits), (12, 16, 1))
        self.assertEqual(count([()] * 5, (), 2, rows, 1, 2).lower, 15)

    def test_interpolation_on_each_translate(self):
        # Two controls carry no shift. Their four settings reuse a few samples.
        tests = [Test(0, ((0, 1), (4, 1))), Test(0, ((0, 1), (1, -1), (5, 1)))]
        weights = [(0, 0), (0, 1), (2, -1), (-3, 4), (0, -1), (1, 1)]
        r = count(weights, (0, 0), 4, tests, 1, 2)
        self.assertEqual(r.lower, brute(weights, (0, 0), tests))
        self.assertLess(r.samples, r.retained_settings)

    def test_multiple_signed_tests_and_vector_equations(self):
        rng = Random(713)
        trials = 0
        for _ in range(450):
            k = rng.randrange(2, 9)
            h = rng.randrange(1, min(5, k))
            width = rng.randrange(3)
            weights = [tuple(rng.randint(-2, 2) for _ in range(width)) for _ in range(k)]
            bits = [rng.randrange(2) for _ in range(k)]
            target = tuple(sum(w[j] * b for w, b in zip(weights, bits)) for j in range(width))
            rows = []
            for _ in range(rng.randrange(8)):
                terms = [(i, rng.choice((-1, 1))) for i in rng.sample(range(h), rng.randrange(h + 1))]
                if rng.randrange(5):
                    terms.append((rng.randrange(h, k), rng.choice((-1, 1))))
                rows.append(Test(rng.randrange(-1, 2), tuple(terms), rng.choice((-1, 1))))
            actual = brute(weights, target, rows)
            for q in range(0, k - h + 1):
                try:
                    r = count(weights, target, h, rows, q, min(q + 1, k - h))
                except ValueError as error:
                    self.assertIn("smaller affine span is empty", str(error))
                    self.assertLess(q, k - h)
                    continue
                self.assertLessEqual(r.lower, actual)
                self.assertGreaterEqual(r.upper, actual)
                if q >= k - h - 1:
                    self.assertEqual((r.lower, r.upper), (actual, actual))
                trials += 1
        self.assertGreater(trials, 1100)

    def test_large_binomial_and_negative_vector(self):
        n = 10000
        r = count([(-1, 3)] * n, (-5000, 15000), 0, [], 0, 0)
        self.assertEqual(r.upper, comb(n, n // 2))
        self.assertEqual(r.lower, r.upper)

    def test_invalid_reduction(self):
        for row in (Test(0, ((0, 2),)), Test(0, ((0, 1), (1, 1)))):
            with self.assertRaises(ValueError):
                count([(), ()], (), 0, [row], 0, 0)
        with self.assertRaises(ValueError):
            count([(0,)], (), 0, [], 0, 0)


if __name__ == "__main__":
    unittest.main()
