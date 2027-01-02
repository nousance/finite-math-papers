"""Independent checks for the limiting ratios of the largest rank balls."""

from fractions import Fraction
from itertools import product
import unittest

from largest_balls import half_ratios
from pattern_ratios import probabilities


def direct(rows, r, left, right):
    """Test all simplex and cube labels, without set partitions."""
    m, n = len(rows), len(rows[0])
    edges = [(i, j) for i in range(m) for j in range(n) if rows[i][j] == "1"]
    hits = 0
    for a in product(range(r + 1), repeat=m):
        for b in product(range(2**r), repeat=n):
            if any(a[i] for i in left) or any(b[j] for j in right):
                continue
            if all(not a[i] or (b[j] & (1 << (a[i] - 1))) == 0 for i, j in edges):
                hits += 1
    return Fraction(hits, (r + 1)**m * 2**(r*n))


class PatternTests(unittest.TestCase):
    def test_small_graphs_and_marks(self):
        for r in (1, 2):
            for entries in product("01", repeat=6):
                rows = ("".join(entries[:3]), "".join(entries[3:]))
                cols = tuple("".join(row) for row in zip(*rows))
                for left, right in (((), ()), ((1,), (0, 2))):
                    values = probabilities(rows, r, marked_rows=left, marked_columns=right)
                    a = direct(rows, r, left, right)
                    b = direct(cols, r, right, left)
                    self.assertEqual(values, {
                        "simplex_on_rows": a, "simplex_on_columns": b, "mean": (a + b) / 2,
                    })

    def test_four_largest(self):
        for r in range(1, 20):
            top = half_ratios(r)
            for k in (2, 4):
                self.assertEqual(probabilities(["11"] * k, r)["mean"], top[f"X{k}"])
            shared = probabilities(["1111", "1100", "0011"], r)["mean"]
            rectangle = probabilities(["11"] * 6, r)["mean"]
            self.assertEqual(shared, Fraction(
                2*r**4 + 57*r**3 + 402*r**2 + 883*r + 512, 512*(r+1)**4,
            ))
            delta = r*(6775 + 13031*r + 1305*r**2 - 1937*r**3 - 712*r**4 - 30*r**5)
            self.assertEqual(rectangle - shared, Fraction(delta, 8192*(r+1)**6))
            self.assertEqual(rectangle > shared, r <= 2)
            self.assertLess(max(rectangle, shared), top["X4"])

    def test_marked_limits(self):
        for r in (1, 2, 7):
            for count in (2, 3, 4):
                marks = range(count)
                result = probabilities(["0"] * count, r, marked_rows=marks)["mean"]
                self.assertEqual(result, (Fraction(1, (r+1)**count) + Fraction(1, 2**(r*count))) / 2)
                self.assertEqual(result, probabilities(["111"] * count, r, marked_rows=marks)["mean"])

    def test_invalid(self):
        for rows in ([], [""], ["1", "11"], ["2"], [(1,)]):
            with self.assertRaises(ValueError):
                probabilities(rows, 1)
        with self.assertRaises(ValueError):
            probabilities(["1"], 0)
        with self.assertRaises(ValueError):
            probabilities(["1"], 2, marked_columns=[1])


if __name__ == "__main__":
    unittest.main()
