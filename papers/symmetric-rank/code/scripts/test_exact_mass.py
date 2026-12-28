"""Finite checks of Lemma E against rational ranks and exact probability mass."""

from fractions import Fraction
from itertools import product
from math import comb
import unittest

from exact_mass import finish, hub_success, lower
from principal_blocks import independent_rows


def template(n, t, p, hubs, free, parts):
    """Explicit independent reconstruction. None denotes a free bit."""
    if p <= Fraction(1, 2):
        a = ((t - 3 * (t % 2)) // 2) if hubs else t
    elif free:
        a = ((t - 1) // 2 if hubs else t - 1)
    else:
        a = (t - parts) // 2 if hubs else t - parts
    entries = {}
    for j in range(n):
        for i in range(j + 1):
            if i == j and not free:
                continue
            if p <= Fraction(1, 2) and i == j:
                bit = 0
            elif j < a or (hubs and i < a):
                bit = None
            elif p <= Fraction(1, 2):
                bit = int(hubs and t % 2 and a <= i < j < a + 3)
            elif free:
                bit = int(not (hubs and t % 2 == 0 and i == j == a))
            elif i < a:
                bit = 1
            else:
                bit = int((j - i) % parts != 0)
            entries[i, j] = bit
    return entries


def mass(n, entries, p, target):
    positions = [ij for ij, bit in entries.items() if bit is None]
    matrix = [[0] * n for _ in range(n)]
    for (i, j), bit in entries.items():
        matrix[i][j] = matrix[j][i] = bit
    counts = [0] * (len(positions) + 1)
    for bits in product((0, 1), repeat=len(positions)):
        for (i, j), bit in zip(positions, bits, strict=True):
            matrix[i][j] = matrix[j][i] = bit
        rank = len(independent_rows(matrix))
        if rank > target:
            raise AssertionError("the template exceeded the target")
        if rank == target:
            counts[sum(bits)] += 1
    return sum(c * p**j * (1-p)**(len(positions)-j) for j, c in enumerate(counts))


class ExactMassTests(unittest.TestCase):
    def test_all_small(self):
        for n in range(2, 6):
            for t in range(2, n+1):
                for p, hubs, free in product((Fraction(1, 3), Fraction(3, 5)), (False, True), (False, True)):
                    choices = [None]
                    if p > Fraction(1, 2) and not free:
                        choices = [h for h in range(2, t+1) if not hubs or (t-h) % 2 == 0]
                    for h in choices:
                        with self.subTest(n=n, t=t, p=p, hubs=hubs, free=free, parts=h):
                            b = lower(n, t, p, hubs=hubs, free_diagonal=free, parts=h)
                            e = template(n, t, p, hubs, free, h)
                            self.assertEqual(len(e), comb(n, 2) + (n if free else 0))
                            zeros, ones = list(e.values()).count(0), list(e.values()).count(1)
                            self.assertEqual((zeros, ones), (b.forced_zeros, b.forced_ones))
                            prob = mass(n, e, p, t)
                            self.assertGreater(b.conditional, 0)
                            self.assertLessEqual(b.conditional, prob)
                            self.assertLessEqual(b.probability, prob * p**ones * (1-p)**zeros)

    def test_drift_recurrence(self):
        # Independent full-width probability recurrence, with no truncation
        # of unreachable starting defects and no common denominator.
        for q, diagonal in product((Fraction(1, 2), Fraction(6, 7)), (False, True)):
            K = 20
            values = [Fraction(1)] + [Fraction(0)] * K
            for steps in range(K+1):
                self.assertEqual(values[0], finish(steps, q, diagonal=diagonal))
                if steps == K:
                    break
                updated = []
                for d in range(len(values)-1):
                    failure = 1 - (1-q)**(1 if diagonal else 2) if d == 0 else q**d
                    targets = values[max(0, d-1):d+2]
                    updated.append((1-failure)*targets[0] + failure*min(targets))
                values = updated

    def test_examples(self):
        self.assertEqual(lower(6, 5, "3/5").probability, Fraction(4251528, 30517578125))
        self.assertEqual(lower(6, 5, "3/5", hubs=True).probability, Fraction(419904, 244140625))
        self.assertEqual(hub_success(0, 0, Fraction(3, 4)), 1)
        for n, t, p in ((1, 1, 0.5), (3, 4, 0.5), (3, 2, 1)):
            with self.assertRaises(ValueError):
                lower(n, t, p)
        with self.assertRaises(ValueError):
            lower(7, 5, "3/5", hubs=True, parts=2)
        with self.assertRaises(ValueError):
            lower(7, 5, "3/5", free_diagonal=True, parts=3)


if __name__ == "__main__":
    unittest.main()
