"""Finite checks for the corank counts and the proof in Appendix B."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, prod
import unittest

from bounds import counts, exponent_loss, linear_cutoff, sparse_cutoff, uniform_cutoffs


def rank(rows):
    """Direct rational rank by fraction-free row operations."""
    rows = list(rows)
    answer = 0
    while rows:
        first = rows.pop()
        if any(first):
            pivot = next(i for i, v in enumerate(first) if v)
            rows = [
                tuple(first[pivot] * x - row[pivot] * y for x, y in zip(row, first))
                for row in rows
            ]
            answer += 1
    return answer


def _collisions(entries):
    hist = Counter(sum(v * b for b, v in zip(mask, entries)) % 4
                   for mask in product((0, 1), repeat=len(entries)))
    return Fraction(4 * sum(count ** 2 for count in hist.values()), 4 ** len(entries))


class BoundsTest(unittest.TestCase):
    def test_written_loss(self):
        self.assertEqual(exponent_loss(2, 1), 1)
        self.assertLess(exponent_loss(2**23, 2**9), Fraction(1, 2))
        self.assertEqual(exponent_loss(10**8, 1), Fraction(1541 + 1025 * 10000, 10**8))
        self.assertEqual(exponent_loss(10**8 + 1, 1), Fraction(1541 + 1025 * 10001, 10**8 + 1))
        for n, e in ((2**12700 - 1, 12699), (2**12700, 12700), (2**12700 + 1, 12700)):
            self.assertEqual(exponent_loss(n, n - 1), Fraction(6350, e))
        for n, k in ((1, 1), (2, 0), (3, 4)):
            with self.assertRaises(ValueError):
                exponent_loss(n, k)

    def test_direct_enumeration(self):
        for m, n in ((1, 2), (2, 4), (3, 3), (3, 4)):
            for bits in (False, True):
                alphabet = (0, 1) if bits else (-1, 1)
                hist = Counter(
                    rank(word[i:i + n] for i in range(0, m * n, n))
                    for word in product(alphabet, repeat=m * n)
                )
                for k in range(1, m + int(bits)):
                    b = counts(m, n, k, bits=bits)
                    p = b.probabilities()
                    self.assertEqual(p["exact"], (Fraction(hist[m - k], 1 << (m * n)),) * 2)
                    tail = sum(hist[i] for i in range(m - k + 1))
                    self.assertEqual(p["tail"], (Fraction(tail, 1 << (m * n)),) * 2)

    def test_cpp_counts(self):
        for m, hist in (
            (4, [1, 225, 6750, 36000, 22560]),
            (5, [1, 961, 118800, 3159750, 17760600, 12514320]),
            (6, [1, 3969, 1807806, 190071000, 5295204600, 34395777360, 28836612000]),
        ):
            self.assertEqual(sum(hist), 1 << (m * m))
            for r in range(m):
                b = counts(m + 1, m + 1, m - r)
                self.assertEqual(b, counts(m, m, m - r, bits=True))
                self.assertLessEqual(b.exact_lower, hist[r])
                self.assertLessEqual(hist[r], b.exact_upper)
                self.assertLessEqual(b.tail_lower, sum(hist[:r + 1]))
                self.assertLessEqual(sum(hist[:r + 1]), b.tail_upper)

    def test_boundaries(self):
        for u in (16, 17, 23, 31, 32, 33, 256, 257, 1009):
            prev = u - 1 if u > 16 else None
            old = 1 << (211 * u)
            new = (1 << 61) * u * u
            self.assertEqual(uniform_cutoffs(old - 1)[0], prev)
            self.assertEqual(uniform_cutoffs(old)[0], u)
            self.assertEqual(uniform_cutoffs(new - 1)[1], prev)
            self.assertEqual(uniform_cutoffs(new)[1], u)
            n = (1 << 66) * u * u * (u - 1).bit_length()
            self.assertEqual(sparse_cutoff(n - 1, 1), prev)
            self.assertEqual(sparse_cutoff(n, 1), u)
            k = n // (u << 56)
            self.assertEqual(sparse_cutoff(n, k), u)
            self.assertEqual(sparse_cutoff(n, k + 1), prev)

    def test_linear_cutoff(self):
        for w in (16, 17, 31, 32, 256, 1009, (1 << 512) + 3):
            e = w << 61
            self.assertEqual(linear_cutoff(e - 1), w - 1 if w > 16 else None)
            self.assertEqual(linear_cutoff(e), w)
            self.assertEqual(linear_cutoff(e + 1), w)
        self.assertIsNone(linear_cutoff(0))
        with self.assertRaises(ValueError):
            linear_cutoff(-1)

    def test_overlap_identity(self):
        # Relative to the uniform measure on Z/4. Each squared mask factor
        # is rational. Check Parseval and the subset step after taking powers.
        for entries in product(range(4), repeat=4):
            def spectrum(block, z):
                values = (1, Fraction(1, 2), 0, Fraction(1, 2))
                return prod(values[(v * z) % 4] for v in block)

            self.assertEqual(sum(spectrum(entries, z) for z in range(4)), _collisions(entries))
            for size in (1, 2, 3):
                subsets = list(combinations(entries, size))
                for z in (1, 2, 3):
                    mean = sum(spectrum(block, z) for block in subsets) / Fraction(comb(4, size))
                    self.assertLessEqual(spectrum(entries, z) ** size, mean ** 4)

    def test_multiple_deletions(self):
        # Of all three-bit rows exactly 2^(3-d) satisfy a prescribed system
        # of d independent homogeneous equations modulo two.
        words = tuple(range(8))
        for d in range(1, 4):
            for basis in combinations(words[1:], d):
                images = Counter(tuple((x & v).bit_count() % 2 for v in basis) for x in words)
                if len(images) == 1 << d:
                    self.assertEqual(images[(0,) * d], 1 << (3 - d))

    def test_empty_ranges(self):
        for args in ((0, 2, 1), (1, 1, 1), (2, 3, 0), (4, 3, 1)):
            with self.assertRaises(ValueError):
                counts(*args)
        with self.assertRaises(ValueError):
            sparse_cutoff(5, 6)
        with self.assertRaises(ValueError):
            uniform_cutoffs(-1)


if __name__ == "__main__":
    unittest.main()
