"""Independent checks for the marked pattern count and sampler of Section 21."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb
from random import Random
import unittest

from patterns import Pattern, Patterns


def stirling(n, k):
    row = [1] + [0] * k
    for _ in range(n):
        row = [0] + [row[i - 1] + i * row[i] for i in range(1, k + 1)]
    return row[k]


def rank(table):
    basis = {}
    for source in table:
        row = list(map(Fraction, source))
        for i in range(len(row)):
            a = row[i]
            if not a:
                continue
            if i not in basis:
                basis[i] = [x / a for x in row]
                break
            row = [x - a * y for x, y in zip(row, basis[i])]
    return len(basis)


def two_losses(table, ratios):
    # Count every label directly using subsets of positions and ordered multipliers.
    labels = Counter()
    zeros = [not any(row) for row in table]
    links = {}
    for i, j in combinations(range(len(table)), 2):
        links[i, j] = sum(all(x * g == y for x, y in zip(table[i], table[j])) for g in ratios)
        labels[Pattern(2, ())] += zeros[i] and zeros[j]
    for i, j, k in combinations(range(len(table)), 3):
        labels[Pattern(1, (2,))] += (
            zeros[i] * links[j, k] + zeros[j] * links[i, k] + zeros[k] * links[i, j]
        )
        labels[Pattern(0, (3,))] += links[i, j] * links[i, k]
    for i, j, k, l in combinations(range(len(table)), 4):
        labels[Pattern(0, (2, 2))] += (
            links[i, j] * links[k, l] + links[i, k] * links[j, l] + links[i, l] * links[j, k]
        )
    return labels


class PatternTests(unittest.TestCase):
    def test_all_three_by_three_tables(self):
        law = {0: Fraction(1, 2), 1: Fraction(1, 3), 2: Fraction(1, 6)}
        model = Patterns(3, 3, 2, law)
        ratios = (Fraction(1, 2), Fraction(1), Fraction(2))
        counts = Counter()
        for flat in product(law, repeat=9):
            table = [flat[i:i + 3] for i in (0, 3, 6)]
            multiplicity = 3**flat.count(0) * 2**flat.count(1)
            for rows in (table, list(zip(*table))):
                for shape, number in two_losses(rows, ratios).items():
                    counts[shape] += multiplicity * number
        brute = {p: Fraction(n, 6**9) for p, n in counts.items() if n}
        self.assertEqual(brute, {p: share * model.expected() for p, share in model.shares().items()})

    def test_fair_rows(self):
        for m in range(2, 14):
            for k in range(1, m):
                for n in (m, m + 1, m + 17):
                    bits = Patterns(m, n, k, {0: "1/2", 1: "1/2"})
                    signs = Patterns(m, n, k, {-1: "1/2", 1: "1/2"})
                    sides = 2 if m == n else 1
                    self.assertEqual(bits.expected() * 2**(k * n), sides * stirling(m + 1, m + 1 - k))
                    self.assertEqual(signs.expected() * 2**(k * n), sides * 2**k * stirling(m, m - k))

    def test_ratio_patterns_with_and_without_zero_anchors(self):
        for law in [
            {0: "1/3", 1: "1/6", "3/2": "1/3", -2: "1/6", 3: 0},
            {-1: "2/5", 2: "1/5", -2: "2/5"},
        ]:
            p = {Fraction(a): Fraction(w) for a, w in law.items()}
            ratios = {y / x for x in p for y in p if x and y}
            model = Patterns(5, 7, 3, p)
            for j in range(1, 4):
                total = 0
                for g in product(ratios, repeat=j):
                    mass = 0
                    for a, w in p.items():
                        weight = w
                        for ratio in g:
                            weight *= p.get(ratio * a, 0)
                        mass += weight
                    total += mass**7
                counted = sum(mass for _, mass in model.choices[j])
                self.assertEqual(total, Fraction(counted, model.scale**(7 * (j + 1))))

    def test_exact_rank_checker(self):
        for flat in product((0, 1), repeat=9):
            a, b, c, d, e, f, g, h, i = flat
            matrix = [flat[t:t + 3] for t in (0, 3, 6)]
            det = a * (e * i - f * h) + b * (f * g - d * i) + c * (d * h - e * g)
            minors = any(
                matrix[r][t] * matrix[s][u] != matrix[r][u] * matrix[s][t]
                for r, s in combinations(range(3), 2)
                for t, u in combinations(range(3), 2)
            )
            self.assertEqual(rank(matrix), 3 if det else 2 if minors else int(any(flat)))

    def test_sampling_obeys_rank_and_support(self):
        rng = Random(211)
        for law in [
            {-1: "1/5", 0: "1/2", 1: "3/10", "7/3": 0},
            {1: "1/2", 2: "1/4", 3: "1/4"},
        ]:
            for m, n, k in [(4, 4, 2), (4, 5, 3), (6, 9, 2)]:
                model = Patterns(m, n, k, law)
                support = {Fraction(a) for a, p in law.items() if Fraction(p)}
                for _ in range(80):
                    rows = model.sample(rng)
                    self.assertEqual((len(rows), len(rows[0])), (m, n))
                    self.assertLessEqual(rank(rows), m - k)
                    self.assertTrue(all(set(row) <= support for row in rows))

    def test_transition_constants(self):
        for k in (2, 3, 4):
            for j in range(1, k + 1):
                self.assertEqual(
                    k * (j + 1) + 2 * comb(j + 1, 2),
                    j * (2 * k + 2) - (j - 1) * (k - j),
                )
        # A rare letter of mass 1/150. Both shapes are present at finite n.
        m, n = 90, 670
        model = Patterns(m, n, 2, {1: "149/300", 2: "149/300", 3: "1/150"})
        q = Fraction(149, 150)
        weight = m * q**n
        observed = 2**(2 * n) * model.expected()
        comparison = weight**4 / 8 + weight**3 / 6
        self.assertLess(abs(observed / comparison - 1), Fraction(1, 7))

    def test_products_and_subleading_pairs(self):
        m = 20
        for n in (21, 120):
            model = Patterns(m, n, 2, {0: "1/4", 1: "3/4"})
            shares = model.shares()
            ratio = shares[Pattern(0, (2, 2))] / shares[Pattern(0, (3,))]
            expected = Fraction(3 * (m - 3), 4) * Fraction(25, 28)**n
            self.assertEqual(ratio, expected)
            self.assertEqual(n == 21, ratio > 1)

    def test_empty_and_bad_inputs(self):
        for law in ({}, {1: 1}, {1: "1/2"}, {1: 0.4, 2: 0.6}, {"1": "1/3", "2/2": "2/3"}):
            with self.assertRaises(ValueError):
                Patterns(3, 4, 1, law)
        for args in [(3, 2, 1), (4, 6, 4), (4, 4, 0)]:
            with self.assertRaises(ValueError):
                Patterns(*args, {1: "1/2", 2: "1/2"})


if __name__ == "__main__":
    unittest.main()
