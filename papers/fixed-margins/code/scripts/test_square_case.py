"""Exact checks for Paper 8's examples with no vanishing maximal centered minor."""

from itertools import combinations, product
import unittest

from regular import signatures
from square_case import square_case


def determinant(table):
    """Bareiss elimination with row pivoting and exact integer quotients."""
    a = list(map(list, table))
    n = len(a)
    sign = divisor = 1
    for j in range(n - 1):
        pivot = next((i for i in range(j, n) if a[i][j]), None)
        if pivot is None:
            return 0
        if pivot != j:
            a[j], a[pivot] = a[pivot], a[j]
            sign = -sign
        for i in range(j + 1, n):
            for h in range(j + 1, n):
                q, rem = divmod(a[j][j] * a[i][h] - a[i][j] * a[j][h], divisor)
                if rem:
                    raise ArithmeticError("nonexact quotient")
                a[i][h] = q
        divisor = a[j][j]
    return sign * a[-1][-1]


def subtable(x, indices, columns):
    return [[x[i][j] for j in columns] for i in indices]


class SquareCaseTests(unittest.TestCase):
    def test_seed(self):
        x, _ = square_case(0)
        keep = [i for i in range(14) if i != 7]
        self.assertEqual(determinant(subtable(x, keep, keep)), -3)
        z = [[7 * bit - 3 for bit in row] for row in x]
        choices = list(combinations(range(14), 12))
        self.assertEqual(
            min(abs(determinant(subtable(z, i, j))) for i in choices for j in choices),
            1_977_326_743,
        )

    def test_completions_with_the_same_null_line(self):
        # Retain the exterior of the 14 by 14 example and prescribe its right
        # null line. Full centered minors alone do not force a permutation.
        table, z = square_case(0)
        triple = (0, 2, 13)
        exterior = [row for i, row in enumerate(table) if i not in triple]
        original = [table[i] for i in triple]
        self.assertEqual(len(set(zip(*original))), 8)
        self.assertEqual(len(set(z)), 14)
        choices = list(product((0, 1), repeat=3))
        options = [[c for c in choices if sum(c) == sum(column)] for column in zip(*original)]
        self.assertEqual(sum(len(group) == 3 for group in options), 10)
        regular = 0
        survivors = set()
        for columns in product(*options):
            rows = tuple(zip(*columns))
            if any(sum(row) != 6 for row in rows):
                continue
            regular += 1
            if any(sum(x * y for x, y in zip(row, z)) for row in rows):
                continue
            rank, left = signatures(zip(*exterior, *rows))
            if rank == 13 and len(set(left)) == 14:
                survivors.add(rows)
        self.assertEqual(regular, 4653)
        self.assertEqual(len(survivors), 18)
        self.assertEqual(len({tuple(sorted(rows)) for rows in survivors}), 3)

    def test_joined_blocks(self):
        for s in (0, 1, 2):
            x, v = square_case(s)
            n = 14 * (7 * s + 1)
            self.assertEqual(len(x), n)
            self.assertEqual(len(v), n)
            # Four coordinates give a sparse vector in each centered space.
            self.assertEqual(v[0] + v[3], v[1] + v[2])
            self.assertEqual(len(set(v)), n)
            for row in (*x, *zip(*x)):
                self.assertEqual(len(row), n)
                self.assertTrue(set(row) <= {0, 1})
                self.assertEqual(sum(row), 3 * n // 7)
                self.assertEqual(sum(a * b for a, b in zip(row, v)), 0)
            # A nonzero cofactor and the two null relations give rank exactly n-1.
            indices = range(n - 1)
            self.assertNotEqual(determinant(subtable(x, indices, indices)), 0)

    def test_invalid_input(self):
        for s in (-1, 1.0, True):
            with self.assertRaises(ValueError):
                square_case(s)


if __name__ == "__main__":
    unittest.main()
