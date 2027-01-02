"""Independent small counts for the terms below one quarter. Standard library only."""

from fractions import Fraction
from itertools import product
from pathlib import Path
import re
import unittest

from corank_two import rank, sign_words
from singularity_terms import (
    CUTOFF, coefficient, exceeds, joint, label, lines, lower_ratio, table, two_magnitudes, beats_quarter,
)


class Terms(unittest.TestCase):
    def test_masses_and_spans(self):
        """Compare each short type with the sign words themselves."""
        listed = {(p, u, q, v) for p, u, q, v, _ in lines()}
        for size in range(3, 9):
            for u in range(1, size):
                v = size - u
                for p, q in ((2, 1), (3, 1), (3, 2), (4, 1), (4, 3), (5, 1), (5, 2)):
                    relation = [p] * u + [q] * v
                    words = [w for w in sign_words(size) if not sum(a * b for a, b in zip(relation, w))]
                    mass = Fraction(len(words), 2**size)
                    self.assertEqual(mass, two_magnitudes(p, u, q, v))
                    closed = bool(words) and rank(words) == size - 1
                    self.assertEqual(closed and mass >= CUTOFF, (p, u, q, v) in listed)

    def test_three_magnitudes(self):
        """Closed relations with three magnitudes stay below the cutoff."""
        for size in (3, 4, 5, 6):
            for relation in product(range(1, 6), repeat=size):
                if list(relation) != sorted(relation, reverse=True) or len(set(relation)) < 3:
                    continue
                words = [w for w in sign_words(size) if not sum(a * b for a, b in zip(relation, w))]
                if Fraction(len(words), 2**size) >= CUTOFF:
                    self.assertLess(rank(words), size - 1)

    def test_lines_per_label_set(self):
        """Counts on one side for a fixed set of labels."""
        counts = {label(l): coefficient(l) // 2 for l in lines() if l[1] + l[3] <= 5}
        self.assertEqual(counts, {"1^2": 2, "1^4": 8, "2^1 1^4": 80})

    def test_joint_counts(self):
        for j, common, agree in ((2, 1, 1), (2, 2, 1), (4, 3, 1), (4, 0, 0)):
            total = 0
            second = [0] * (10 - common) + [1] * agree + [-1] * (common - agree) + [1] * (j - common)
            first = [1] * 10 + [0] * (j - common)
            for w in sign_words(10 + j - common):
                total += not sum(a * b for a, b in zip(first, w)) and not sum(
                    a * b for a, b in zip(second, w)
                )
            self.assertEqual(total, joint(j, common, agree))

    def test_ranges(self):
        by_type = {label(l): exceeds(l) for l in lines() if CUTOFF < l[4] < Fraction(1, 4)}
        self.assertEqual(len(by_type), 11)
        self.assertEqual(by_type["1^10"], list(range(14, 1850)))
        self.assertEqual(by_type["2^2 1^4"], [])
        others = [n for name, r in by_type.items() if name != "1^10" for n in r]
        self.assertEqual((min(others), max(others)), (13, 259))

    def test_bound(self):
        for n in (25, 26, 40, 100, 1849):
            self.assertTrue(beats_quarter(n))
        self.assertFalse(beats_quarter(24))
        self.assertGreater(lower_ratio(40), 1 - Fraction(2, 10**7))

    def test_table_in_paper(self):
        source = Path(__file__).parents[2] / "expansion-orders.typ"
        if not source.exists():
            self.skipTest("the source of the section is not in this copy")
        printed = [
            re.findall(r"\$(-\d+\.\d\d)\$", line)
            for line in source.read_text().splitlines() if line.strip().startswith("..row(")
        ]
        rows, quarter = table([20, 100, 1000, 10000])
        expected = [[f"{x:.2f}" for x in (quarter if r[1] == Fraction(1, 4) else r[4])] for r in rows]
        self.assertEqual(printed, expected)


if __name__ == "__main__":
    unittest.main()
