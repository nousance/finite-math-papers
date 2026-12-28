"""Tests of the complete-table encoding, including a cancellation example."""

from itertools import permutations, product
import json
from math import gcd
import random
import unittest

from binary_pairs import Span
from complete_table import IntegerSpan, _sum_test, decode, encode


def transpose(table):
    return list(zip(*table, strict=True))


def saturate(rows):
    space = Span(rows)
    return [w for w in product((0, 1), repeat=len(rows[0])) if w in space]


def canonical(table):
    """Forget both orderings, enumerating permutations of the shorter side."""
    if len(table) > len(table[0]):
        table = transpose(table)
    return min(tuple(sorted(transpose(rows))) for rows in permutations(table))


class CompletionTest(unittest.TestCase):
    def test_all_three_by_three(self):
        # Independently append every cube point in the full column span, then
        # every one in the resulting row span. Only the output is unlabelled.
        for entries in product((0, 1), repeat=9):
            rows = [entries[i:i + 3] for i in (0, 3, 6)]
            expected = saturate(transpose(saturate(transpose(rows))))
            desc = json.loads(json.dumps(encode(rows)))
            actual = decode(desc)
            self.assertEqual((len(actual), len(actual[0])), (len(expected), len(expected[0])))
            self.assertEqual(canonical(actual), canonical(expected), rows)

    def test_nontrivial_generator(self):
        rows = [[0, 1, 1], [1, 0, 1], [1, 1, 0], [1, 0, 0]]
        encoded = encode(rows)
        generators = encoded["generators"]
        self.assertEqual(len(generators), 4)
        self.assertNotIn(generators[-1], IntegerSpan(generators[:3]))
        result = decode(encoded)
        self.assertEqual(len(result), 8)
        self.assertEqual(len(result[0]), 4)

    def test_false_positive_without_integer_filter(self):
        rows = [[1, 1, 0, 0], [1, 0, 1, 0], [1, 0, 0, 1], [1, 1, 1, 1]]
        encoded = encode(rows)
        self.assertEqual(encoded["upper"], [4, 1, 1, 1, 4, 1, 1, 4, 1, 4])
        z2 = (1, 1, 1, -1)
        x2 = tuple(sum(a * b for a, b in zip(z2, col)) for col in transpose(rows))
        self.assertEqual(x2, (2, 0, 0, 0))
        self.assertEqual(_sum_test(z2, encoded["upper"], 2), 0)
        self.assertNotIn((1, 0, 0, 0), IntegerSpan(encoded["generators"]))
        matrix = decode(encoded)
        self.assertEqual((len(matrix), len(matrix[0])), (5, 16))

    def test_repeated_and_zero(self):
        self.assertEqual(decode(encode([[0] * 4] * 3)), [[0]])
        self.assertEqual(decode(encode([[1] * 4] * 3)), [[0, 0], [0, 1]])

    def test_dimension_and_size_bound(self):
        rng = random.Random(1729)
        for d in range(1, 9):
            for _ in range(5):
                rows = [rng.choices([0, 1], k=d + 1) for _ in range(d + 3)]
                r = Span(rows).dim()
                desc = encode(rows)
                self.assertLessEqual(len(desc["generators"]), r + ((r ** r).bit_length() - 1) // 2)
                size = r * (r + 1) // 2
                self.assertEqual(len(desc["upper"]), size)
                self.assertTrue(all(0 <= x <= size for x in desc["upper"]))
                table = decode(desc)
                self.assertEqual(Span(table).dim(), r)
                self.assertEqual(len(table), len(set(map(tuple, table))))
                self.assertEqual(len(table[0]), len(set(transpose(table))))

    def test_integer_span_against_determinants(self):
        rng = random.Random(991)
        for _ in range(250):
            vectors = [rng.choices(range(-7, 8), k=2) for _ in range(5)]
            index = gcd(*(a * d - b * c for a, b in vectors for c, d in vectors))
            if index == 0:
                continue
            lattice = IntegerSpan(vectors)
            for x, y in product(range(-3, 4), repeat=2):
                expected = all((x * b - y * a) % index == 0 for a, b in vectors)
                self.assertEqual((x, y) in lattice, expected)

    def test_invalid_data(self):
        for table in ([], [[]], [[0], [1, 0]], [[2]], [[1.0]]):
            with self.assertRaises(ValueError):
                encode(table)
        for desc in (
            {}, {"upper": [1], "generators": []},
            {"upper": [0], "generators": [[0]]},
            {"upper": [0], "generators": [[1]]},
            {"upper": [1, 0], "generators": [[1]]},
            {"upper": [2], "generators": [[1]]},
        ):
            with self.assertRaises(ValueError):
                decode(desc)


if __name__ == "__main__":
    unittest.main()
