"""Finite checks for the one-hyperplane construction in Paper 7, Section 10.5.

The four-bit model checks a whole smaller construction. Other tests exercise
features absent from that model. None establishes an asymptotic estimate.
"""
from collections import Counter
from itertools import product
from math import comb, cos, isqrt, pi, prod

import unittest


def four_parts(digit, signed, low0, low1):
    """Pack a four-part model as one equation with strictly positive weights.

    The data bits are x, y, a and b. On the middle part, requiring a+b=1
    spaces the count by two. There is just one pair x,y, with coefficient
    zero in the matching equality. Its sign is (-1)^(x-y). Two further
    binary integers give the first multiplicity, and a pair of bits gives
    the second. Both pairs are shared across parts.
    """
    rows = []

    def row(constant=0, **terms):
        rows.append((constant, terms))

    def gated_bit(name, flag, data):
        # Exactly one of the four flags is set. A string like "lm" is l+m.
        terms = {bit: 1 for bit in flag}
        terms.update({data: 1, name: -2, "par_" + name: -1})
        row(**terms)

    row(-1, f=1, l=1, m=1, d=1)
    gated_bit("lx", "ld", "x")
    gated_bit("ly", "ld", "y")
    row(lx=1, ly=1, l=-1, d=-1)
    gated_bit("dy", "d", "y")
    gated_bit("ma", "md", "a")
    gated_bit("mb", "md", "b")
    row(ma=1, mb=1, m=-1, dy=-1)
    gated_bit("mx", "m", "x")
    gated_bit("my", "m", "y")
    gated_bit("both", "x", "my")
    row(z0=1, z1=2, w0=1, w1=2, f=-1, m=-1, l=1-digit, d=1-low0,
        dy=low0-low1, both=-2*signed, mx=signed)
    row(first=1, second=1, my=-1)

    coefficients = Counter()
    radix, constant = 1, 0
    for offset, terms in rows:
        constant += radix * offset
        for name, coefficient in terms.items():
            coefficients[name] += radix * coefficient
        radix *= 1 + abs(offset) + sum(map(abs, terms.values()))

    size = len(coefficients)
    weights = [radix + coefficient for coefficient in coefficients.values()]
    weights.extend(radix << j for j in range(size.bit_length()))
    return weights, radix * size - constant


def halves(weights):
    """Enumerate the two halves of a small example without reading its rows."""
    def all_sums(part):
        values = [0]
        for w in part:
            values += [v + w for v in values]
        return Counter(values)

    cut = len(weights) // 2
    return all_sums(weights[:cut]), all_sums(weights[cut:])


def coefficient(lo, hi, target):
    return sum(n * hi[target - k] for k, n in lo.items())


class PackedExamples(unittest.TestCase):
    def test_interval(self):
        # The contributions are 32, 8 * digit, 24 + 2 * signed, low0 + 2 * low1.
        for target in range(56, 88):
            digit, residual = divmod(target - 56, 8)
            signed = int(residual >= 6)
            low1, low0 = divmod(residual - 2 * signed, 2)
            weights, total = four_parts(digit, signed, low0, low1)
            self.assertEqual(len(weights), 35)
            self.assertTrue(all(w > 0 for w in weights) and total > 0)
            lo, hi = halves(weights)
            self.assertEqual(coefficient(lo, hi, total), target)
        print("Packed four-part model checked at every count from 56 through 87.")

    def test_worked_example(self):
        """Section 10.5 counts 919 subsets at the coefficient of degree 40686."""
        modes = [(0, 192), (0, 16), (1, 1)]
        pairs = list(product(range(2), repeat=4))
        for h in (1, 2):
            responses = [0, 0, 0]
            for x, a, u, b in pairs:
                t = (x-u) + 2*(a-b)
                if t % h:
                    continue
                d = (h-1)*(x-u) + (h-2)*(a-b)
                sign = 1 if (t//h) % 2 == 0 else -1
                n = (2-abs(d)) * (1+u+b)
                responses[0] += n
                responses[1] += n*sign*x
                responses[2] += n*sign*a
                modes.append((d, (1+u+b)*(6+sign*(3*x+a))))
            self.assertEqual(responses, [48, 6, 0] if h == 1 else [32, 0, 4])

        self.assertEqual(len(modes), 27)
        self.assertEqual(sum(d for d, v in modes), 1)
        self.assertEqual(sum(v-1 for d, v in modes), 484)
        weights = [28*d + 84*(v-1) - 1 for d, v in modes]
        target = 29 + sum(weights)
        self.assertEqual(target, 40686)
        weights.extend([28, *(84 << j for j in range(8))] * 2)
        self.assertEqual(len(weights), 45)
        self.assertGreater(min(weights), 0)

        # Read only the final weights. Multiply the binomials directly and
        # discard all terms above the target since the weights are positive.
        counts = [1] + [0]*target
        for w in weights:
            for i in range(target, w-1, -1):
                counts[i] += counts[i-w]
        self.assertEqual(counts[target], 919)
        print("Verified 919 subsets at degree 40686 on 45 positive weights.")

    def test_central(self):
        for n in (0, 1, 2, 3):
            weights, total = four_parts(n, 1, 1, 2)
            expected = 56 + 8*n + 2 + 5
            weights.append(2*total + 1)
            extra = sum(weights) - 2*total
            self.assertGreater(extra, 0)
            weights.append(extra)
            self.assertEqual(sum(weights), 2 * (total + extra))
            self.assertEqual(coefficient(*halves(weights), total + extra), 2*expected)


def high_power(i):
    return 1 << (i.bit_length() - 1)


def response(j, h, width, repeats):
    """Direct row counts. The signed coefficient is a sum of integer squares."""
    group = high_power(h)
    net = [Counter() for _ in range(j + 1)]
    blur = Counter(sum(v) for v in product(range(width), repeat=repeats))
    for row in product((0, 1), repeat=j):
        active = [i for i, bit in enumerate(row, 1) if bit]
        raw = sum(i - h for i in active)
        turns, residue = divmod(sum(map(high_power, active)), group)
        sign = (-1) ** turns
        for offset, mult in blur.items():
            key = raw + offset, residue
            for i in [0, *active]:
                net[i][key] += sign * mult
    return net


def fourier(j, h, width, repeats):
    # A slightly oversized period keeps S-S' strictly inside (-Q,Q).
    period = j*j + width*repeats + 1
    group = high_power(h)
    total = 0.0
    for k in range(period):
        theta = (k - period//2) / period
        norm = sum(cos(2*pi*theta*(v-w)) for v in range(width) for w in range(width))
        for u in range(1, 2*group, 2):
            total += norm**repeats * prod(
                4 * cos(pi*((i-h)*theta + u*high_power(i)/(2*group)))**2
                for i in range(1, j+1) if i != h
            )
    return total / (period * group)


class RowChecks(unittest.TestCase):
    def test_cancellation_and_average(self):
        count = 0
        for j in (1, 3, 7):
            for h in range(1, j + 1):
                for width, repeats in ((2, 0), (3, 1), (4, 2)):
                    totals = response(j, h, width, repeats)
                    for i, net in enumerate(totals):
                        if i != h:
                            self.assertTrue(all(v == 0 for v in net.values()))
                    coefficient = sum(v*v for v in totals[h].values())
                    self.assertGreater(coefficient, 0)
                    self.assertAlmostEqual(fourier(j, h, width, repeats), coefficient,
                                           delta=1e-6)
                    count += 1
        print(f"Verified {count} signed row coefficients against finite Fourier sums.")


def moduli(d):
    # Largest powers of the primes up to 4d, in increasing prime order.
    modulus = 1
    for prime in range(2, 4*d + 1):
        if any(prime % i == 0 for i in range(2, isqrt(prime) + 1)):
            continue
        q = prime
        while q * prime <= 4*d:
            q *= prime
        yield q
        modulus *= q
        if modulus >= 1 << (2*d):
            return


def retained(n, b):
    result = [1]
    for i in range(1, n//2 + 1):
        value = comb(n, i)
        if value >= result[-1] << b:
            result.append(value)
    return result


class Arithmetic(unittest.TestCase):
    def test_tables(self):
        for d in range(2, 129):
            qs = list(moduli(d))
            self.assertTrue(all(4*d < q*q and q <= 4*d for q in qs))
            self.assertGreaterEqual(prod(qs), 1 << (2*d))

        for d in range(2, 8):
            qs = list(moduli(d))
            lookup = {tuple(y % q for q in qs): y for y in range(1 << (2*d))}
            self.assertEqual(len(lookup), 1 << (2*d))

            def square(x):
                return lookup[tuple(((x % q)**2) % q for q in qs)]

            for x, y in product(range(1 << (d-1)), repeat=2):
                self.assertEqual(square(x + y) - square(x) - square(y), 2*x*y)

    def test_inactive(self):
        # For each residual, check all stored values and both flag settings.
        for bits in range(1, 7):
            half = 1 << bits
            for residual, flag in product(range(1-half, half), (0, 1)):
                count = sum(
                    (not flag or r == 0) and residual == r - half*(1 - flag)
                    for r in range(2*half)
                )
                self.assertEqual(count, int(not flag or residual == 0))

    def test_binomial_digits(self):
        total = 0
        for n in range(2, 82):
            b = n.bit_length()
            weights = retained(n, b)
            self.assertLessEqual(len(weights), 1 + n//b)
            values = range(1 << n) if n < 14 else (
                0, 1, (1 << n)-1, (1 << (n-1))+273, (1 << n)//3,
            )
            for x in values:
                residual = x
                for weight in reversed(weights):
                    digit, residual = divmod(residual, weight)
                    self.assertLess(digit, 1 << (2*b))
                self.assertEqual(residual, 0)
                total += 1
        print(f"Greedy binomial expansion checked on {total:,} targets.")

    def test_group_steps(self):
        # Check the exact algebraic inequalities behind the log estimates.
        for b in (10, 31, 74, 255):
            for power in range(3, 16):
                width = 1 << power
                pool = 160 * b * width
                for level in range(power + 1):
                    n = 1 << level
                    step = isqrt((80*b)**2 * (width//n))
                    last = (n-1)*step
                    self.assertLessEqual(2*step*n, pool)
                    self.assertLessEqual(6*step**2*n, 240*b*pool)
                    if n >= 8:
                        self.assertGreaterEqual(last*(last-1), 28*b*n*pool)

    def test_data_budgets(self):
        # Stress both ends and intermediate widths with exact, large integers.
        for p in (64, 101, 128, 256, 512, 1024, 1536, 2048):
            k = 1 << p
            tables = 6 * sum(moduli(p+1))
            for b in (p, 2*p, p*p, isqrt(k)//3, isqrt(k)):
                n = k - 256*b
                width = max(8, 1 << ((n-1)//(12*b*b)).bit_length())
                j = 2*width - 1
                rows = 2*j * (1 + 8*5*p)
                pool = 320*b*width
                self.assertLessEqual(rows + pool + tables, n)
                self.assertLess(2*j, 1 << p)
                self.assertLess(80*b*isqrt(width) + 80*b, 1 << p)
                m = (2*n + b - 1)//b
                self.assertGreater(28*b*width, m)
                self.assertLessEqual(1 + (n-m)//b, m)


if __name__ == "__main__":
    unittest.main()
