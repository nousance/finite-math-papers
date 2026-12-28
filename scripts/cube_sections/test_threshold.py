"""Independent brute force checks of the three outcomes and the returned rows."""

from fractions import Fraction
from itertools import combinations_with_replacement, product
from random import Random
import unittest

from threshold import Test, compare, last_position


def solutions(k, tests):
    return {
        bits for bits in product((0, 1), repeat=k)
        if all(
            row.offset + sum(bits[i] * c for i, c in row.terms) in (0, row.target)
            for row in tests
        )
    }


def sign(p, alpha):
    return "<" if p < alpha else ">" if p > alpha else "="


class ComparisonTests(unittest.TestCase):
    def check(self, k, tests, thresholds):
        full = solutions(k, tests)
        p = Fraction(len(full), 1 << k)
        for alpha in thresholds:
            result = compare(k, tests, alpha)
            self.assertEqual(result.sign, sign(p, alpha), (tests, alpha))
            reduced = solutions(k, [tests[i] for i in result.subsystem])
            self.assertEqual(sign(Fraction(len(reduced), 1 << k), alpha), result.sign)
            if result.retained is not None:
                self.assertLessEqual(result.retained, p)
                self.assertEqual(result.tail, result.retained < p)
                terms = 1 << len(result.controls)
                cap = last_position(alpha, terms) + terms + 1
                self.assertLessEqual(len(result.subsystem), terms * cap)
            if result.sign == "=":
                self.assertEqual(reduced, full)
                relevant = result.determining_inputs
                projections = {tuple(x[i] for i in relevant) for x in full}
                self.assertEqual(len(projections) << (k - len(relevant)), len(full))
                self.assertLessEqual(len(relevant), len(result.controls) + terms * (cap - 1))
            else:
                self.assertIsNone(result.determining_inputs)

    def test_all_two_input_tables_and_triples(self):
        representatives = {}
        for c0, c1, c2 in product(range(-2, 3), repeat=3):
            for target in (-2, -1, 1, 2):
                row = Test.dense([c0, c1, c2, target])
                representatives[frozenset(solutions(2, [row]))] = row
        self.assertEqual(len(representatives), 16)
        for tests in combinations_with_replacement(representatives.values(), 3):
            self.check(2, tests, [Fraction(n, 12) for n in range(1, 13)])

    def test_several_controls_and_signed_targets(self):
        rng = Random(128)
        for _ in range(550):
            k = rng.randrange(1, 9)
            tests = [
                Test.dense([
                    rng.choice([-1, 0, 0, 0, 1]),
                    *(rng.choice([-1, 0, 0, 0, 1]) for _ in range(k)),
                    rng.choice([-2, -1, 1, 1, 2]),
                ])
                for _ in range(rng.randrange(8))
            ]
            p = Fraction(len(solutions(k, tests)), 1 << k)
            self.check(k, tests, {p or Fraction(1, 128), Fraction(1, 3), Fraction(3, 4)})

    def test_constants_and_empty_system(self):
        self.check(0, [], [Fraction(1), Fraction(2, 3)])
        self.check(0, [Test(2, ())], [Fraction(1, 3)])
        self.check(5, [Test(0, ()), Test(-3, (), -3)], [Fraction(1)])

    def test_conflicting_unary_restrictions(self):
        rows = [Test(0, ((1, 2),)), Test(-2, ((1, 2),))]
        self.assertEqual(compare(2, rows, Fraction(1, 3)).subsystem, (0, 1))
        self.check(2, rows, [Fraction(1, 3), Fraction(1)])

    def test_knowing_that_the_tail_exists_breaks_a_tie(self):
        n = 3000
        rows = [Test(0, ((0, 1), (i, 1))) for i in range(1, n + 1)]
        r = compare(n + 1, rows, Fraction(1, 2))
        self.assertEqual(r.sign, ">")
        self.assertEqual(r.retained, Fraction(1, 2))
        self.assertTrue(r.tail)
        self.assertLessEqual(len(r.subsystem), 7)
        self.assertEqual(compare(n + 1, rows, Fraction(5001, 10000)).sign, "<")

    def test_tail_below_threshold(self):
        tests = [Test(0, ((i, 2),)) for i in range(9)]
        r = compare(9, tests, Fraction(1, 3))
        self.assertTrue(r.tail)
        self.assertEqual(r.retained, 0)
        self.check(9, tests, [Fraction(1, 3), Fraction(1, 512)])

    def test_exposure_stops_before_large_enumeration(self):
        many = [Test(0, ((2 * i, 1), (2 * i + 1, 1))) for i in range(100)]
        r = compare(200, many, Fraction(1, 2), max_controls=0)
        self.assertEqual((r.sign, r.subsystem, r.retained), ("<", (0, 1, 2), None))
        large = [Test(0, tuple((i, 1) for i in range(10000)))]
        self.assertEqual(compare(10000, large, Fraction(1, 10)).sign, "<")

    def test_ones_and_gaps(self):
        for b in range(1, 55):
            for a in range(1, b + 1):
                for n in (1, 2, 7):
                    alpha = Fraction(a, b)
                    e = last_position(alpha, n)
                    self.assertLessEqual(e, (n + 1) * b.bit_length())
                    prefix = (a << e) // b
                    self.assertEqual(prefix % 2, 1)
                    self.assertLessEqual(prefix.bit_count(), n + 1)
                    if prefix * b != a << e:
                        self.assertEqual(prefix.bit_count(), n + 1)

    def test_carry_cutoff(self):
        for n in range(1, 6):
            for alpha in (Fraction(1, 2), Fraction(1, 3), Fraction(5, 8), Fraction(1)):
                cutoff = last_position(alpha, n) + n
                for exponents in combinations_with_replacement(range(cutoff + 4), n):
                    full = sum(1 << (cutoff + 3 - e) for e in exponents)
                    if full > 1 << (cutoff + 3):
                        continue
                    kept = sum(1 << (cutoff + 3 - e) for e in exponents if e <= cutoff)
                    target = alpha * (1 << (cutoff + 3))
                    expected = ">" if kept == target and full > kept else sign(kept, target)
                    self.assertEqual(expected, sign(full, target))

    def test_malformed_input(self):
        for k, rows in [
            (2, [Test(0, ((0, 1), (0, -1)))]),
            (2, [Test(0, ((2, 1),))]),
            (2, [Test(0, (), 0)]),
            (2, [Test(0, ((0, 0),))]),
            (-1, []),
        ]:
            with self.assertRaises(ValueError):
                compare(k, rows, Fraction(1, 2))
        for a in (0.5, Fraction(0), Fraction(3, 2)):
            with self.assertRaises(ValueError):
                compare(2, [], a)
        with self.assertRaises(ValueError):
            compare(2, [Test.dense([0, 1, 1, 1])], Fraction(1, 2), max_controls=1)


if __name__ == "__main__":
    unittest.main()
