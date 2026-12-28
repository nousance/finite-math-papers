"""Compare row reduction with original fair signs and lazy steps."""

from collections import Counter
from fractions import Fraction
from itertools import product
from math import prod
from unittest import TestCase

from check_walk_gap import check
from walk_gap import classify


def direct(matrix, p):
    n = len(matrix[0])

    def image(word):
        return tuple(sum(x * y for x, y in zip(row, word)) for row in matrix)

    counts = Counter(map(image, product((-1, 1), repeat=n)))
    q = 1 - 2 * p
    z = sum(prod(p if x else q for x in word) for word in product((-1, 0, 1), repeat=n)
            if not any(image(word)))
    return counts, z


class WalkGap(TestCase):
    def test_three_cases(self):
        self.assertEqual(classify([[1, 1, 0, 0], [0, 0, 1, -1]], [0, 0]).kind, "pairs")
        self.assertEqual(classify([[1, 1, 0], [0, 1, -1]], [0, 0]).kind, "triple")
        self.assertEqual(classify([[1, 1, 0], [0, 0, 1]], [0, -1]).kind, "pin")

    def test_nontrivial_row_basis(self):
        rows = [[1, -1, 1, 1, 0], [3, -3, 1, 1, 0], [-1, 1, -1, -1, 0]]
        result = classify(rows, [0, 0, 0])
        self.assertEqual(result.rank, 2)
        self.assertEqual(result.blocks, (((1, 1), (0, 1)), ((3, 1), (2, -1)), ((4, 1),)))
        self.assertEqual(result.score, 1)

    def test_rational_shift(self):
        result = classify([[Fraction(1, 7), 0], [1, 0]], [Fraction(-1, 7), -1])
        self.assertEqual(result.pins, ((0, -1),))
        self.assertEqual(result.score, Fraction(451, 480))

    def test_direct_counts(self):
        for matrix in [
            [[1, 1, 1, 1]],
            [[2, 3, -1], [1, -2, 1]],
            [[1, 0, 0], [0, 1, -1]],
            [[1, -1, 0], [0, 1, 1]],
            [[1, -1, 0, 0], [0, 1, 1, 0], [0, 0, 1, 1]],
            [[1, -1, 0, 0, 0, 0], [0, 1, 1, 0, 0, 0],
             [0, 0, 0, 1, 1, 0], [0, 0, 0, 0, 1, 1]],
        ]:
            for p in (Fraction(1, 32), Fraction(1, 41), Fraction(13, 997)):
                counts, z = direct(matrix, p)
                alpha = (1 - 2 * p) ** 2 + 2 * p ** 2
                for target, count in counts.items():
                    answer = classify(matrix, target, p)
                    exact = (2 * alpha) ** answer.rank * count / (2 ** len(matrix[0]) * z)
                    if answer.score is not None:
                        self.assertEqual(exact, answer.score)
                    self.assertEqual(answer.kind == "below", exact < answer.cutoff)

    def test_empty_and_impossible(self):
        self.assertEqual(classify([], []).score, 1)
        self.assertEqual(classify([[], []], [0, 1]).score, 0)
        self.assertEqual(classify([[0, 0]], [0]).rank, 0)
        self.assertEqual(classify([[2], [1]], [1, 1]).score, 0)
        self.assertEqual(classify([[1]], [0]).score, 0)

    def test_domain(self):
        for p in (0, -1, Fraction(1, 31)):
            with self.assertRaises(ValueError):
                classify([[0]], [0], p)
        with self.assertRaises(ValueError):
            classify([[1, 0], [0]], [0, 1])
        with self.assertRaises(ValueError):
            classify([[1]], [])

    def test_all_short_lengths_over_the_interval(self):
        for n, expected in enumerate([2, 5, 18, 117, 1788], 1):
            counts, _ = check(n)
            self.assertEqual(sum(counts.values()), expected)
