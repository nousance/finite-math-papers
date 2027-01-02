"""Independent integer and small-configuration checks of Appendix C."""

from decimal import Decimal
from itertools import combinations, permutations, product
from math import comb, factorial
import sys
import unittest

from residual import _DOWN, _UP, _difference, _weights, first_width, minimum, shares
from test_bounds import rank


def onto(n, j):
    return sum((-1) ** (j - i) * comb(j, i) * i**n for i in range(1, j + 1))


class ResidualTest(unittest.TestCase):
    def test_power_difference(self):
        for b in (1, 2, 73, 2 ** 254, 2 ** 500):
            for n in (0, 1, 2, 3, 17, 88, 1111):
                exact = (b + 1) ** n - b ** n
                self.assertLessEqual(_difference(_DOWN, b, n), exact)
                self.assertGreaterEqual(_difference(_UP, b, n), exact)

    def test_weights_by_inclusion_exclusion(self):
        # Enough occupied boxes for the 10^-100 bound here, but small
        # enough exponents to use independent full integer arithmetic.
        for r, x, y in ((5, 2400, 440), (16, 9000, 2200), (18, 12000, 2145)):
            h, b = r - 1, 2 ** (r - 2)
            j = 2 * onto(x, 2 * h) * ((b + 1) ** y - b ** y)
            q = onto(x, r + 1) // factorial(r + 1)
            v = 8 * comb(r + 1, 4) * factorial(h) * q * (3 * b // 2) ** y
            lo = _weights(_DOWN, r, x, y)
            hi = _weights(_UP, r, x, y)
            for low, high, exact in zip(lo, hi, (j, v), strict=True):
                self.assertLessEqual(2 * low.as_integer_ratio()[0], low.as_integer_ratio()[1] * exact)
                self.assertGreaterEqual(2 * high.as_integer_ratio()[0], high.as_integer_ratio()[1] * exact)

    def test_widths_and_endpoints(self):
        for r, n in ((16, 918172), (32, 4892579), (64, 23964142), (512, 2281535821)):
            m = minimum(r)
            self.assertEqual(first_width(r, m), n)
            self.assertGreater(shares(r, m, n - 1)[f"{2*r-2} rows"][0], Decimal("0.5"))
            self.assertGreater(shares(r, m, n)[f"{r+1} rows"][0], Decimal("0.5"))
            square = list(shares(r, m, m).values())
            self.assertEqual(square[:2], square[2:])
            self.assertLessEqual(square[0][0], Decimal("0.5"))
            self.assertGreater(square[0][0], Decimal("0.49999"))
        with self.assertRaises(ValueError):
            minimum(15)
        with self.assertRaises(ValueError):
            first_width(16, 655359)
        with self.assertRaises(ValueError):
            shares(16, 700000, 699999)

    def test_pair_automorphisms(self):
        # r = 4. In the full model, all five column types occur. Count
        # signed row permutations preserving the projective column set.
        h = 3
        zero = (1,) * (2 * h)
        ordinary = {
            tuple(a for v in (1,) + x for a in (v, -v))
            for x in product((1, -1), repeat=h - 1)
        }
        self.assertTrue(all(rank(ordinary - {v}) == h for v in ordinary))
        words = ordinary | {zero}
        self.assertEqual(rank(words), h + 1)
        signed = words | {tuple(-x for x in w) for w in words}
        count = sum(
            all(tuple(v[i] * s for i, s in zip(perm, flips)) in signed for v in words)
            for perm in permutations(range(2 * h)) for flips in signed
        )
        self.assertEqual(count, 2 ** (h + 1) * factorial(h))

    def test_four_term_hyperplanes(self):
        for r in range(4, 8):
            words = [(1,) + v for v in product((1, -1), repeat=r)]
            seen = set()
            for support in combinations(range(r + 1), 4):
                for signs in product((1, -1), repeat=3):
                    accepted = tuple(
                        w for w in words if not sum(w[i] * s for i, s in zip(support, (1,) + signs))
                    )
                    self.assertEqual(len(accepted), 3 * (1 << (r - 3)))
                    self.assertEqual(rank(accepted), r)
                    seen.add(accepted)
            self.assertEqual(len(seen), 8 * comb(r + 1, 4))

    def test_two_extra_constraints(self):
        # Every pair of different excluded triples rules out at least
        # 3/8 of the cube, even when they overlap in two coordinates.
        words = list(product((1, -1), repeat=6))
        excluded = [
            {i for i, w in enumerate(words) if w[a] == s * w[b] == t * w[c]}
            for a, b, c in combinations(range(6), 3)
            for s, t in product((1, -1), repeat=2)
        ]
        self.assertEqual(min(len(x | y) for x, y in combinations(excluded, 2)), 24)

    def test_integer_estimates_for_the_smallest_ranks(self):
        for r in range(16, 151):
            h, u = r - 1, 1 << (r - 1)
            b = u // 2
            self.assertLessEqual((3 * u // 4) * (r + 1) * 100, 85 * 2 * h * (b + 1))
            for k in range(1, r - 4):
                q = r - k
                small = 3 * (q + 1) * (1 << k) // 4 + 1
                if 2 * k >= r:
                    self.assertGreater(small ** 2, r * u)
                elif k >= 2:
                    self.assertGreater(small, 2 * h)
                    self.assertLessEqual(4 * q * (u + k * (1 << k)), (4 * h - k) * u)
                else:
                    for t in range(1, 2 * h - small + 1):
                        self.assertLessEqual(8 * r * (1 << t), b)


def check_width_example():
    """Replay Table 1 from exact, untruncated inclusion and exclusion."""
    r, m = 16, 655360
    h, b = r - 1, 1 << (r - 2)

    def weights(x, y):
        j = 2 * onto(x, 2 * h) * ((b + 1) ** y - b ** y)
        s = onto(x, r + 1) // factorial(r + 1)
        v = 8 * comb(r + 1, 4) * s * (3 * b // 2) ** y * factorial(h)
        return [j, v]

    for n in (918171, 918172):
        values = weights(m, n) + weights(n, m)
        total = sum(values)
        print(n, total.bit_length(), "bits in 2^(r+1) (r-1)! R")
        if (values[1] > values[0]) != (n == 918172):
            raise ValueError("unexpected order")
        for v, (key, (low, high)) in zip(values, shares(r, m, n).items(), strict=True):
            a, b_low = low.as_integer_ratio()
            c, b_high = high.as_integer_ratio()
            if a * total > b_low * v or c * total < b_high * v:
                raise ValueError("fraction outside the stated enclosure")
            print(key, v * 10**16 // total, "parts in 10^16")


if __name__ == "__main__":
    if sys.argv[1:] == ["--table"]:
        check_width_example()
    else:
        unittest.main()
