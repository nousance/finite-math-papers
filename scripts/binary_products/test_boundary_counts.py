"""Compare support and maximal-pair formulas to the stored enumerations."""

from collections import defaultdict
from fractions import Fraction
from math import factorial
from pathlib import Path
import unittest

from binary_pairs import maximal_pairs
from boundary_counts import by_spans, choices, loss, profile, split_area, support_size, weight, words
from frontier import optimum


def inputs():
    root = Path(__file__).resolve().parent
    candidates = [root.parents[1] / "data/enumeration", root.parents[1] / "papers/binary-products/enumeration"]
    data = next(path for path in candidates if (path / "checks/next_joint.txt").exists())
    C = defaultdict(dict)
    for file in ("inputs/upstream/coefficients.txt", "checks/next_coefficients.txt"):
        for line in (data / file).read_text().splitlines():
            d, i, j, count = map(int, line.split())
            C[d][i + 1, j + 1] = count
    J = {}
    for line in (data / "checks/next_joint.txt").read_text().splitlines():
        a, b, q, count = map(int, line.split())
        J[a, b, q] = count
    return C, J


class BoundaryChecks(unittest.TestCase):
    def test_support_and_maximal_counts(self):
        C, _ = inputs()
        for d in range(1, 7):
            possible = {(a, b) for x, y in maximal_pairs(d)
                        for a in range(d + 1, x + 1) for b in range(d + 1, y + 1)}
            self.assertEqual(possible, set(C[d]))
            self.assertEqual(len(possible), support_size(d))
            for (a, q), items in words(d).items():
                self.assertEqual(weight(items, q, q) * factorial(a) * factorial(q), C[d][a, q])

    def test_column_capacity(self):
        C, J = inputs()
        self.assertEqual(len(J), 3111)
        largest = {}
        for a, b, q in J:
            largest[a, b] = max(q, largest.get((a, b), 0))
        self.assertEqual(set(largest), set(C[6]))
        for a, b in C[6]:
            self.assertEqual(largest[a, b], optimum(6, a).b)
        checked, via_spans = 0, 0
        for (a, q), items in words(6).items():
            for b in range(7, q + 1):
                short = all(q - b <= loss(w)[0] for w in items)
                if not short and q > 17:
                    continue
                value = weight(items, q, b, enumerate_spans=True) * factorial(a) * factorial(b)
                self.assertEqual(value, J[a, b, q])
                checked += int(short)
                via_spans += int(not short)
        print(f"rank 7 boundary counts: {checked} by the closed formula and {via_spans} more by spans")

    def test_loss_at_all_short_words(self):
        from itertools import product
        for d in range(1, 5):
            for w in product("IU", repeat=d - 1):
                word = w[0] + "".join(w) if w else "I"
                q = 1
                for letter in word:
                    q = q * 2 if letter == "I" else q + 1
                least, _ = loss(word)
                for j in range(least + 1):
                    self.assertEqual(choices(word, q, q - j), by_spans(word, q - j))

    def test_two_words_contribute(self):
        items = words(25)[18448, 18448]
        self.assertEqual(len(items), 2)
        value = weight(items, 18448, 18448)
        self.assertEqual(value, 2 * weight(items[:1], 18448, 18448))
        self.assertEqual(value, Fraction(2, (1 << 25) * factorial(4) * factorial(10)
                                         * factorial(6) * factorial(4)))

    def test_support_by_quotas_and_area(self):
        for d in range(1, 11):
            self.assertEqual(support_size(d), sum(optimum(d, a).b - d for a in range(d + 1, (1 << d) + 1)))
            rects = [(1 << k, k << (d - k)) for k in range(1, d + 1)]
            both = rects + [(y, x) for x, y in rects]
            exact = sum(max(y for x, y in both if x >= t) for t in range(1, (1 << d) + 1))
            self.assertEqual(split_area(d), exact)

    def test_profile_by_integration(self):
        # Integrate the envelope independently on intervals between switches.
        for d in range(2, 230):
            self.assertEqual(profile(d), profile(2 * d))
            t = Fraction(1 << ((2 * d // 3).bit_length() - 1), d)
            cuts = sorted({Fraction(0), t, 1 - t, Fraction(1)})
            # Only the middle transition needs the dyadic heights. On the
            # two outer intervals the correct height follows by dominance.
            def g(x):
                if x <= cuts[1]:
                    return (1 - x) / 2
                if x >= cuts[2]:
                    return x / 2
                w = t if x < t else 2 * t
                return (x / w - Fraction(1, 2)) * max(1 - x, w) + (1 - x / w) * max(1 - x, w / 2)

            area = sum((v - u) * (g(u) + 4 * g((u + v) / 2) + g(v)) / 6
                       for u, v in zip(cuts, cuts[1:]))
            self.assertEqual(area, profile(d))


if __name__ == "__main__":
    unittest.main()
