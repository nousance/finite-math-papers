"""Independent finite checks for the estimation and experimental design examples."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import ceil
from unittest import TestCase

from group_sizes import equal_groups, mixed_groups
from nine_trials import contributions, dice, distance, law, obstruction


def ordered(n, original):
    # After the halfway move each slot numerator gains twelve, denominator 72.
    by_count = Counter()
    for word in product(range(3), repeat=n):
        probability = 0
        for weight, values in original:
            mass = weight
            for i in word:
                mass *= values[i] + 12
            probability += mass
        by_count[tuple(sorted(word.count(i) for i in range(3)))] += probability
    return {counts: Fraction(num, 14 * 72 ** n) for counts, num in by_count.items()}


class NineTrials(TestCase):
    def test_ordered_outcomes(self):
        original = {
            "A": [(3, (1, 17, 18)), (11, (3, 11, 22))],
            "B": [(11, (2, 13, 21)), (3, (6, 7, 23))],
        }
        for side, raw in original.items():
            for n in [8, 9]:
                table = ordered(n, raw)
                self.assertEqual(sum(table.values()), 1)
                self.assertEqual(table, law(dice(side), n))

    def test_transport_plan(self):
        self.assertEqual(distance(dice("A"), dice("B")), Fraction(5, 126))
        self.assertEqual(min(4 * x + 10 * (3 - x) + 2 * (11 - x) + 4 * x for x in range(4)), 40)

    def test_billion_groups(self):
        terms = contributions(law(dice("A"), 9), law(dice("B"), 9))
        self.assertEqual([ceil(10 ** 15 * x) for x in terms],
                         [1, 3, 15, 184, 81, 67, 186, 505, 1407, 1798, 1972, 2081])
        self.assertLess(30 * 10 ** 9 * sum(terms), Fraction(1, 4))
        self.assertEqual(obstruction(9), (30140746115, Fraction(5, 504)))
        self.assertEqual(obstruction(8), (None, Fraction(5, 504)))

    def test_symmetric_form(self):
        # Permutations and relabellings preserve the real part of the cube root
        # in the formula for a string of nine throws.
        p, q = (law(dice(side), 9) for side in ("A", "B"))
        counts = Counter()
        residues = Counter()
        for word in product(range(3), repeat=9):
            key = tuple(sorted(word.count(i) for i in range(3)))
            counts[key] += 1
            residues[key] += 2 if sum(word) % 3 == 0 else -1
        for key, count in counts.items():
            self.assertIn(residues[key], [2 * count, -count])
            self.assertEqual(p[key] - q[key], -Fraction(528 * 30**3, 2 * 72**9) * residues[key])
            self.assertGreater(min(p[key], q[key]), Fraction(count, 2 * 3**9))
        upper = 30 * 10**9 * Fraction(528 * 30**3, 24**9)**2 / 4
        self.assertLess(upper, Fraction(219, 1000))

    def test_ninth_power(self):
        for rho in [Fraction(1), Fraction(1, 3), Fraction(2, 5)]:
            a, b = dice("A", rho), dice("B", rho)
            self.assertEqual(law(a, 8), law(b, 8))
            p, q = law(a, 9), law(b, 9)
            tv = sum(abs(p[x] - q[x]) for x in p) / 2
            self.assertEqual(tv, Fraction(1375, 1492992) * rho ** 9)
            self.assertEqual(distance(a, b), Fraction(5, 63) * rho)

    def test_domain(self):
        with self.assertRaises(ValueError):
            obstruction(0)
        with self.assertRaises(ValueError):
            obstruction(9, -1)


class Designs(TestCase):
    def test_rounding_and_total(self):
        for b, h in product(range(1, 6), repeat=2):
            length = b * (2 * h - 1)
            for budget in [length, 2 * length, 7 * length, 4608, 10 ** 6]:
                for build in (equal_groups, mixed_groups):
                    rows = build(budget, b, h)
                    self.assertTrue(all(row.length > 0 and row.groups > 0 for row in rows))
                    self.assertLessEqual(sum(row.trials for row in rows), budget)
                row, = equal_groups(budget, b, h)
                if h == 1:
                    self.assertEqual(row.length, budget)
                else:
                    self.assertGreater((row.length + 1) ** (2 * length - 1), budget ** (length - 1))
                    if row.length > length:
                        self.assertLessEqual(row.length ** (2 * length - 1), budget ** (length - 1))

    def test_levels(self):
        for j in range(7):
            budget = 18 * (j + 1) * 4 ** j
            plan = mixed_groups(budget, 3, 2)
            self.assertEqual(len(plan), 2 * (j + 1))
            self.assertTrue(all(row.trials == 9 * 4 ** j for row in plan))
            self.assertEqual(plan[-1].length, 9 * 4 ** j)
            self.assertLess(len(mixed_groups(budget - 1, 3, 2)), len(plan))

    def test_labelled_pair(self):
        plan = mixed_groups(10000, 1, 2)
        self.assertEqual(plan[0].groups, 1)
        self.assertEqual(plan[1].groups, plan[0].length)
        for i, row in enumerate(plan[2:]):
            self.assertLess((row.groups - 1) ** 2, 8 ** i)
            self.assertGreaterEqual(row.groups ** 2, 8 ** i)
            self.assertEqual(4 ** i * row.length, plan[0].length)

    def test_impossible(self):
        for build in (equal_groups, mixed_groups):
            for args in [(8, 3, 2), (0, 1, 1), (50, 0, 2), (50, 3, -1)]:
                with self.assertRaises(ValueError):
                    build(*args)
