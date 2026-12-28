"""Counts for the fixed-length and varying-probability theorem."""

from fractions import Fraction
from itertools import permutations, product
from math import prod
from unittest import TestCase

from block_bound import optimum
from check_walk_gap import directions, dot

P = Fraction(1, 32)


def enumerate_words(p, rows, target):
    n = len(p)
    fair = sum(all(dot(a, w) == t for a, t in zip(rows, target))
               for w in product((-1, 1), repeat=n))
    lazy = sum(prod(u if x else 1 - 2 * u for x, u in zip(w, p))
               for w in product((-1, 0, 1), repeat=n)
               if all(dot(a, w) == 0 for a in rows))
    return Fraction(fair, 2 ** n), lazy


class BlockBound(TestCase):
    def test_examples(self):
        self.assertEqual(list(map(len, optimum([P] * 7, 5).blocks)), [4, 3])
        self.assertEqual(list(map(len, optimum([P] * 4, 2).blocks)), [2, 2])
        self.assertEqual(optimum([P] * 3 + [Fraction(1, 27002)], 2).blocks, ((0, 1, 2), (3,)))

    def test_balanced_in_all_ranks(self):
        q = 1 - 2 * P
        alpha = q ** 2 + 2 * P ** 2
        for n in range(18):
            for k in range(n + 1):
                answer = optimum([P] * n, k)
                self.assertEqual(len(answer.blocks), n - k)
                if k < n:
                    sizes = list(map(len, answer.blocks))
                    self.assertEqual(sum(sizes), n)
                    self.assertLessEqual(max(sizes) - min(sizes), 1)
                if 2 * k <= n:
                    self.assertEqual(answer.cost, alpha ** k)
                else:
                    self.assertGreater(answer.cost, alpha ** k)

    def test_witnesses(self):
        for p in [
            [], [P], [P] * 5, [Fraction(1, 41), 0, P, Fraction(1, 1000)],
            [0, P, P, 0], [Fraction(1, 37)] * 3 + [Fraction(3, 107)] * 3,
        ]:
            for k in range(len(p) + 1):
                result = optimum(p, k)
                rows, target = result.witness()
                self.assertEqual(len(rows), k)
                fair, lazy = enumerate_words(p, rows, target)
                self.assertEqual(fair, Fraction(1, 2 ** k))
                self.assertEqual(lazy, result.cost)
                self.assertEqual(fair / lazy, result.fair_over_lazy)

    def test_all_assignments_to_four_classes(self):
        # Distinct probabilities, including zero. An orbit for the uniform
        # problem can split, so use all permutations of p for each space.
        for last in (Fraction(0), Fraction(1, 97)):
            p = (P, Fraction(1, 41), Fraction(1, 53), last)
            for rows, _, _ in directions(4):
                rank = len(rows)
                expected = optimum(p, rank).fair_over_lazy
                maximum = 0
                for rates in permutations(p):
                    fair, lazy = enumerate_words(rates, rows, list(map(sum, rows)))
                    maximum = max(maximum, fair / lazy)
                    self.assertLessEqual(maximum, expected)
                self.assertGreater(maximum, 0)

    def test_all_short_pairings_and_partitions(self):
        # Unlabelled partitions via a deliberately redundant assignment of
        # each slot to a numbered group. Independent of the dynamic program.
        p = [P, Fraction(1, 41), Fraction(1, 27002), P, Fraction(1, 35), Fraction(1, 37)]
        for groups in (1, 2, 3, 4):
            costs = []
            for tags in product(range(groups), repeat=len(p)):
                if len(set(tags)) < groups:
                    continue
                cells = [[v for i, v in zip(tags, p) if i == j] for j in range(groups)]
                costs.append(prod(prod(1 - 2 * v for v in cell) + 2 * prod(cell) for cell in cells))
            self.assertEqual(min(costs), optimum(p, len(p) - groups).cost)

    def test_domain(self):
        for p, k in [([0], -1), ([0], 2), ([P], Fraction(1, 2)), ([-P], 0), ([P * 2], 1)]:
            with self.assertRaises(ValueError):
                optimum(p, k)
