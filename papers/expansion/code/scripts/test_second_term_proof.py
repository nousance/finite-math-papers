"""Rational checks of the constants and small finite steps in the second-term draft.

No asymptotic probability bound is inferred by these tests.
"""

from fractions import Fraction as F
from itertools import chain, combinations, product
from math import gcd
from pathlib import Path
import re
import unittest


def log_unit(x):
    """Enclose log x for a rational x in [1,2] by ten positive terms."""
    if not 1 <= x <= 2:
        raise ValueError("the geometric tail bound expects 1 <= x <= 2")
    t = F(x-1, x+1)
    lo = sum(2*t**j/j for j in range(1, 21, 2))
    return lo, lo + 2*t**21/(21*(1-t*t))


def log_bounds(x):
    if x <= 0:
        raise ValueError("logarithm argument must be positive")
    x = F(x)
    if x < 1:
        lo, hi = log_bounds(1/x)
        return -hi, -lo
    k = 0
    while x > 2:
        x /= 2
        k += 1
    lo, hi = log_unit(x)
    a, b = log_unit(2)
    return lo + k*a, hi + k*b


def printed_rows():
    path = Path(__file__).resolve().parents[2]/"companions"/"second-term-law.typ"
    for line in path.read_text(encoding="utf-8").splitlines():
        if line.lstrip().startswith("[$["):
            yield tuple(map(F, re.findall(r"\d+(?:\.\d+)?", line)))


class PriceTests(unittest.TestCase):
    def test_table_and_conditioning(self):
        rows = list(printed_rows())
        self.assertEqual(len(rows), 8)
        end = 0
        b = F(".499")
        for left, right, p, z_print, h_print, gain_print in rows:
            with self.subTest(p=p):
                self.assertEqual(left, end)
                self.assertGreater(right, left)
                end = right
                self.assertTrue(0 < p < F(1, 2))
                self.assertTrue(F(".70") <= 1-2*p*(1-p) <= F(".95"))
                z_upper = -2*log_bounds(1-2*p)[0]/b
                entropy_lower = -p*log_bounds(p)[1] - (1-p)*log_bounds(1-p)[1]
                log_ratio = log_bounds((1-p)/p)[1]
                self.assertLess(z_upper, z_print)
                self.assertLess(z_print, 1)
                self.assertGreater(entropy_lower, h_print)
                self.assertGreater(entropy_lower-right, F(".002"))
                self.assertLess(log_ratio, 4)
                log_two = log_unit(2)[0]
                log_gain = log_two if z_upper <= F(1, 4) else (1-z_upper)*log_two/3
                self.assertGreater(left+log_gain, gain_print)
                self.assertGreaterEqual(gain_print, F(".295"))
        self.assertGreaterEqual(end, log_unit(F(4, 3))[1]+F("1e-11"))
        self.assertGreater(log_bounds(F(".999"))[0]+F(".295"), F(".293"))

    def test_other_costs(self):
        bound = log_unit(F(4, 3))[1]+F("1e-11")
        self.assertLess(bound, F(".29"))
        self.assertLess(log_bounds(F(".75")-F("5e-11"))[1], -bound-F("1e-11"))
        self.assertGreater(F(".31")-F(".005")*log_unit(2)[1], bound)
        self.assertLess(F(".32")+F(".99")*log_bounds(F(".51"))[1]/2, F("-.01"))
        self.assertLess(log_unit(F(10001, 9999))[1], F(".001"))
        self.assertGreater(F(".995")*F(".292"), bound)
        self.assertGreater(F(1, 8)*F("1e-8")**2-F("8e-10")*F("1e-8"), F("4e-18"))
        self.assertLess(F("3e-10")/(2*(F(".5")-F("1e-10"))**2), F("8e-10"))
        self.assertGreater(1-F("1e-8")/F(".005"), F(".9999"))


def multiples_in_kernel(columns, q):
    for x in product(range(q), repeat=3):
        if all(sum(a*b for a, b in zip(x, row)) % q == 0 for row in zip(*columns)):
            yield x


def independent(x, y, p):
    return any(
        (x[i]*y[j] - x[j]*y[i]) % p for i, j in combinations(range(3), 2)
    )


def removable(columns, i, q):
    a, b = [c for j, c in enumerate(columns) if i != j]
    return any(
        all((s*x+t*y-z) % q == 0 for x, y, z in zip(a, b, columns[i]))
        for s, t in product(range(q), repeat=2)
    )


class RemovalTests(unittest.TestCase):
    def test_prime_power_and_mixed_orders(self):
        # At rank two the exponent is gcd of the minors divided by
        # gcd of the entries. Compare with direct modular span tests.
        orders = {2: [(2, 2)], 3: [(3, 3)], 4: [(2, 4)], 5: [(5, 5)], 6: [(2, 2), (3, 3)]}
        found = set()
        rejected = set()
        small = combinations(product(range(-2, 3), repeat=2), 3)
        # In the small box no nonzero column vanishes modulo 3 or 5.
        # Include one indispensable column at each of those primes.
        extra = [((p, 0), (0, p), (0, 1)) for p in (3, 5)]
        for columns in chain(small, extra):
            minors = [a*d-b*c for (a, b), (c, d) in combinations(columns, 2)]
            determinant_gcd = gcd(*minors)
            if not determinant_gcd:
                continue
            exponent = determinant_gcd // gcd(*(x for col in columns for x in col))
            for q, factors in orders.items():
                if exponent % q:
                    continue
                found.add(q)
                removable_at_all = set(range(3))
                for p, power in factors:
                    kernel = list(multiples_in_kernel(columns, power))
                    self.assertTrue(any(independent(x, y, p) for x, y in combinations(kernel, 2)))
                    removable_at_all &= {
                        i for i in range(3) if any(x[i] % p for x in kernel)
                    }
                direct = {i for i in range(3) if removable(columns, i, q)}
                self.assertEqual(direct, removable_at_all)
                if len(direct) < 3:
                    rejected.add(q)
        self.assertEqual(found, set(orders))
        self.assertEqual(rejected, set(orders))

    def test_sumsets_on_small_groups(self):
        checked = 0
        for q in range(2, 12):
            for mask in range(1, 1 << q):
                words = [i for i in range(q) if mask >> i & 1]
                sums = {(i+j) % q for i in words for j in words}
                if any(
                    set(range(start, q, step)) <= sums
                    for step in range(1, q) if q % step == 0 for start in range(step)
                ):
                    continue
                checked += 1
                self.assertGreaterEqual(len(sums), 2*len(words)-1)
        self.assertGreater(checked, 100)


if __name__ == "__main__":
    unittest.main()
