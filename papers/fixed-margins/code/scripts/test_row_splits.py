"""Finite checks of the two-row counting step in Paper 8, Lemma 14.2.

This 40 by 40 table was built by preserving the first two moments of each
row's set of ones when swapping entries. A column on the parabola (j,j²)
therefore gives two explicit coordinates of the centered right kernel.
We verify everything below from the displayed table alone.
"""

from itertools import combinations
from math import gcd, lcm
import unittest

from regular import check_regular, signatures, switch


ROWS = """
d844fb316a 5995cc68ba c7152e5574 750d4d35cc 969b12e5c6
742e98bb45 4d6e4a85f2 715a4ec39a 2ee9097785 a72527b496
aaa8b3c1f8 8ec5b14b72 56b6123eb4 29f37806cd 5963e19c2e
b8893f5343 659b0d9b23 72949ee30d 27f803ec59 f00ed4dcac
c477a0cbb1 5d50c5cf61 c31e6e921d 1daf0a4796 aa68ae6c66
3b1637348b ca985bb519 4f4a954e6a b06e74d0b9 92f2b82e3a
a703f984e5 7289f46a59 2e71e19c1e 1d8df9029b 9c64e66372
ca94763b85 8af3913965 a5e2457acc 51f586a8e3 a17b4b9817
"""
TABLE = [bytes(map(int, f"{int(row, 16):040b}")) for row in ROWS.split()]


def integer_points(rows):
    rank, basis = signatures(rows)
    if rank != 38:
        raise AssertionError(rank)
    den = lcm(*(x.denominator for row in basis for x in row))
    return [(int(x * den), int(y * den)) for x, y in basis]


def area(a, b, c):
    return (b[0] - a[0]) * (c[1] - a[1]) - (b[1] - a[1]) * (c[0] - a[0])


class SwitchingCounts(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        check_regular(TABLE)
        cls.left = integer_points(zip(*TABLE))
        cls.right = integer_points(TABLE)

    def test_no_short_ternary_vector(self):
        """A balanced ternary vector on ≤4 indices would equate two points or pair sums."""
        for points in (self.left, self.right):
            self.assertEqual(len(set(points)), 40)
            sums = {(a+c, b+d) for (a, b), (c, d) in combinations(points, 2)}
            self.assertEqual(len(sums), 780)
        for row in TABLE:
            for power in (0, 1, 2):
                self.assertEqual(sum((2*x-1) * j**power for j, x in enumerate(row)), 0)

    def test_no_vanishing_maximal_minor(self):
        # Adjoining the constant column to each basis gives a centered kernel
        # basis. Every triple of its rows is independent on both sides.
        for points in (self.left, self.right):
            self.assertTrue(all(area(a, b, c) != 0 for a, b, c in combinations(points, 3)))

    def test_many_tables_with_one_common_relation(self):
        i, j = 0, 2
        rel = [area(self.left[i], self.left[j], p) for p in self.left]
        scale = gcd(*rel)
        rel = [x // scale for x in rel]
        self.assertEqual([s for s, x in enumerate(rel) if not x], [i, j])
        self.assertEqual(sum(x % 2 for x in rel), 20)
        # Give each of four switches its own columns. All 16 tables keep
        # both margins and the same normalized relation, even at rank 39.
        pairs = [(3, 37), (4, 35), (9, 29), (16, 25)]
        outputs = set()
        for mask in range(16):
            table = TABLE
            for bit, (a, b) in enumerate(pairs):
                if mask >> bit & 1:
                    table = switch(table, (i, j, a, b))
            check_regular(table)
            self.assertEqual([sum((2*x-1)*z for x, z in zip(col, rel))
                              for col in zip(*table)], [0] * 40)
            self.assertEqual(signatures(table)[0], 38 + bool(mask))
            outputs.add(tuple(table))
        self.assertEqual(len(outputs), 16)


if __name__ == "__main__":
    unittest.main()
