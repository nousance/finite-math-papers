"""Check the affine encoder against exhaustive cube and dimension calculations."""

from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import comb
import random
import unittest

from cube_hosts import common_name, direction, encode, pack_rows, rows_and_pivots
from principal_blocks import independent_rows


def rank(rows):
    # Separate implementation using integer elimination.
    return len(independent_rows(rows))


def subsets(points, empty=True):
    for size in range(int(not empty), len(points)+1):
        yield from combinations(points, size)


def common_lower(a, b, da, db, overlap, ambient):
    # Drop all geometric restrictions except the necessary dimension inequalities.
    # This gives a lower bound on the cost of every rational subspace.
    return min(
        max(Fraction(1), Fraction(a * 2**(3*h), 2**(4*i)),
            Fraction(b * 2**(3*h), 2**(4*j)))
        for h in range(ambient+1)
        for i in range(min(da, h)+1)
        for j in range(min(db, h)+1)
        if i+j <= h+overlap
    )


class CubeTests(unittest.TestCase):
    def test_entire_three_cube(self):
        points = tuple(product(range(2), repeat=3))
        for words in subsets(points, empty=False):
            host = encode(words)
            d = rank([(*w, 1) for w in words]) - 1
            self.assertTrue(all(host.contains(w) for w in words))
            self.assertEqual(len(host.inputs), d)
            self.assertLessEqual(len(words) * 2**(host.dimension-d), 2**d)
            size = sum(host.contains(v) for v in points)
            self.assertLessEqual(size, 2**host.dimension)
            if len(words) == 2**d:
                self.assertEqual(size, len(words))

    def test_packing_against_all_subsets(self):
        rng = random.Random(218)
        for n in range(8):
            rows = [tuple(rng.randrange(-1, 2) for _ in range(3)) for _ in range(n)]
            for copies in range(1, 5):
                removed, e = pack_rows(rows, copies)
                self.assertEqual(e, rank([row for i, row in enumerate(rows) if i not in removed]))
                expected = min(n-len(a) + copies*rank(a) for a in subsets(rows))
                self.assertEqual(len(removed) + copies*e, expected)
        for rows in product(((0, 0), (1, 0), (0, 1), (1, 1)), repeat=4):
            removed, e = pack_rows(rows, 2)
            expected = min(4-len(a) + 2*rank(a) for a in subsets(rows))
            self.assertEqual(len(removed) + 2*e, expected)

    def test_packing_boundary(self):
        self.assertLess(8*comb(42, 21), 2**42)
        self.assertGreater(8*comb(40, 20), 2**40)
        self.assertLess(16*comb(164, 82), 2**164)
        self.assertGreater(16*comb(162, 81), 2**162)
        # y = sum_i x_i, with enough equal rows to leave one free residual.
        words = [(0,)*44] + [tuple(int(i == j) for i in range(43)) + (1,) for j in range(43)]
        host = encode(words)
        self.assertEqual(len(host.inputs), 43)
        self.assertEqual(host.stored, ())
        self.assertEqual(host.dimension, 44)
        self.assertTrue(all(host.contains(v) for v in words))

    def test_integer_rounding_example(self):
        triangle = [(0, 0, 0), (1, 0, 1), (0, 1, 1)]
        a = [x+y for x in triangle for y in triangle]
        b = [p for p in a if sum(p) == 2]
        self.assertEqual((len(a), len(b)), (9, 4))
        # Without the ceiling, 3 log2(9)+log2(4) would be below 4*3.
        self.assertLess(9**3 * 4, 2**12)
        self.assertEqual(common_name(a, b), (Fraction(9, 8), 3))
        self.assertEqual(common_name(b, a), (Fraction(9, 8), 3))

    def test_two_sets_in_three_cube(self):
        # Collapse only sets with identical directions and cardinalities.
        representatives = {}
        for points in subsets(tuple(product(range(2), repeat=3)), empty=False):
            rows, _ = direction(points)
            key = len(points), tuple(map(tuple, rows))
            representatives[key] = points
        for ((na, u), a), ((nb, v), b) in combinations_with_replacement(representatives.items(), 2):
            overlap = len(u)+len(v)-len(rows_and_pivots(u+v)[1])
            lower = common_lower(na, nb, len(u), len(v), overlap, 3)
            self.assertEqual(common_name(a, b)[0], lower)

    def test_bad_inputs(self):
        for family in ([], [()], [(0,), (0, 1)], [(2,)], [(0.5,)]):
            with self.assertRaises(ValueError):
                encode(family)
        with self.assertRaises(ValueError):
            common_name([(1, 0)], [(0,)])


if __name__ == "__main__":
    unittest.main()
