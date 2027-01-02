"""Check the formulas, actual small rank-one balls and the JSON pipeline."""

from fractions import Fraction
import json
from math import comb
import subprocess
import sys
import unittest

import largest_balls as balls
import line_fibers


def run_script(module, *args, data=None):
    return subprocess.run(
        [sys.executable, "-B", module.__file__, *args],
        input=data, capture_output=True, text=True,
    )


class LargestBallTests(unittest.TestCase):
    def check_table(self, table, n, d):
        self.assertEqual(len(table), n)
        for row in table:
            self.assertEqual(len(row), n)
            self.assertTrue(set(row) <= {0, 1})
            self.assertEqual(sum(row), d)
        self.assertEqual(list(map(sum, zip(*table))), [d] * n)

    def test_crossing(self):
        cert = balls.crossing()
        a, b = map(Fraction, cert["u_interval"])
        low, high = map(Fraction, cert["density_interval"])
        self.assertGreater(balls.crossing_bounds(a)[0], 0)
        self.assertLess(balls.crossing_bounds(b)[1], 0)
        self.assertLess(low, 1 / (2 + b*b))
        self.assertLess(1 / (2 + a*a), high)
        self.assertEqual(high - low, Fraction(1, 10**20))
        self.assertTrue(Fraction("0.39736395") < low < high < Fraction("0.39736396"))

    def test_orientation_average(self):
        # Count the two label orientations before simplifying the polynomials.
        for r in range(1, 13):
            m = r + 1
            limits = balls.half_ratios(r)
            for k in (0, 2, 4):
                a = sum(
                    Fraction(count, m**2 * 2**(k*s))
                    for s, count in enumerate((1, 3*r, r*(r-1)))
                )
                b = sum(
                    Fraction(comb(r, j) * 3**(r-j) * (1+j)**k, 4**r * m**k)
                    for j in range(r+1)
                )
                self.assertEqual(limits[f"X{k}"], (a+b)/2)

    def test_rectangles(self):
        for n, expected in ((4, [26, 17, 26]), (6, [362, 193, 193]), (8, [4762, 2361, 1871])):
            d = n//2
            for k, size in zip((0, 2, 4), expected):
                table = balls.half_center(n, k)
                self.check_table(table, n, d)
                for i, row in enumerate(table):
                    for j, value in enumerate(row):
                        toggle = i % d < k//2 and j % d == 0
                        self.assertEqual(value, (i//d == j//d) ^ toggle)
                self.assertEqual(line_fibers.rank_one_size(table), size)

    def test_all_small_completions(self):
        for n in range(2, 13):
            for d in range(1, n//2+1):
                for x in range(1, d+1):
                    for y in range(1, d+1):
                        zeros = (n-2*(x+y)) * (n-d) + x*x + y*y
                        if zeros < 0:
                            with self.assertRaises(ValueError):
                                balls.checkerboard(n, d, x, y)
                            continue
                        table = balls.checkerboard(n, d, x, y)
                        self.check_table(table, n, d)
                        for i in range(x+y):
                            for j in range(x+y):
                                self.assertEqual(table[i][j], (i < x) != (j < x))
                        size = line_fibers.rank_one_size(table)
                        self.assertGreaterEqual(size, 1 + (comb(x+y, x)-1)**2)

    def test_endpoint_rounding(self):
        for n in range(2, 101):
            for d in range((n+2)//3, n//2+1):
                q, z = n-d, n-2*d
                for name in ("balanced", "asymmetric"):
                    x, y = balls.endpoint_sizes(n, d, name)
                    self.assertEqual(x, y if name == "balanced" else d)
                    self.assertTrue(1 <= y <= x <= d)
                    self.assertGreaterEqual((q-x)**2 + (q-y)**2, q*z)
                    if y < d:
                        next_x = x+1 if name == "balanced" else d
                        self.assertLess((q-next_x)**2 + (q-y-1)**2, q*z)

    def test_rank_one_bounds(self):
        for n in range(2, 15):
            for d in range(1, n//2+1):
                report = balls.rank_one_bounds(n, d)
                lower = report["maximum_ball_lower"]
                upper = report["maximum_ball_upper"]
                self.assertLessEqual(lower, upper)
                for name, data in report["constructions"].items():
                    if name == "blocks":
                        table = balls.block_center(n, d)
                    else:
                        table = balls.checkerboard(n, d, *data["sizes"])
                    self.check_table(table, n, d)
                    actual = line_fibers.rank_one_size(table)
                    self.assertLessEqual(data["guaranteed_moves"] + 1, actual)
                    self.assertLessEqual(actual, upper)
                    if name == "blocks" and n % d == 0:
                        self.assertEqual(actual, 1 + comb(n//d, 2) * (comb(2*d, d)-1)**2)
                        self.assertEqual(lower, upper)

    def test_pipeline(self):
        cases = (
            ("half 8 --rows X0", 4762),
            ("half 8 --rows X2", 2361),
            ("half 8 --rows X4", 1871),
            ("rank-one 12 5 --rows balanced", 11120),
            ("rank-one 12 5 --rows asymmetric", 17763),
            ("rank-one 13 4 --rows blocks", 12772),
        )
        for args, expected in cases:
            center = run_script(balls, *args.split())
            self.assertEqual(center.returncode, 0, center.stderr)
            count = run_script(line_fibers, "2", "--rank-one", data=center.stdout)
            self.assertEqual(count.returncode, 0, count.stderr)
            self.assertEqual(json.loads(count.stdout)["rank_one_ball"], expected)

    def test_reports(self):
        self.assertEqual(json.loads(run_script(balls, "crossing").stdout), balls.crossing())
        report = json.loads(run_script(balls, "half", "8", "--radius", "2").stdout)
        self.assertNotIn("rows", report)
        expected = {"X0": "1", "X2": "7/24", "X4": "1027/6912"}
        self.assertEqual(report["limiting_ratios_to_X0"], expected)
        self.assertIn("asymptotic", report["note"])

    def test_invalid_inputs(self):
        for args in (
            "half 5", "half 2 --rows X4", "half 8 --radius 0",
            "rank-one 10 0", "rank-one 9 5", "rank-one 15 3 --rows balanced",
            "rank-one 12 5 --rows blocks",
        ):
            error = run_script(balls, *args.split())
            self.assertEqual(error.returncode, 2)
            self.assertNotIn("Traceback", error.stderr)


if __name__ == "__main__":
    unittest.main()
