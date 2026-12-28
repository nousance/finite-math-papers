"""Direct checks of low-rank completions, rank-raising switches, and matching counts."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, permutations, product
from math import ceil, comb, factorial
from random import Random
import unittest

from diagonal import rank_counts
from matching import matching_counts
from pairs import scaled
from regular import _split, complete, expand, raise_to, regular, signatures, switch, zero_diagonal
from test_grid import pivots


def enumerate_tables(m, n, d):
    c = m * d // n
    rows = [bytes(int(i in positions) for i in range(n)) for positions in combinations(range(n), d)]
    for prefix in product(rows, repeat=m - 1):
        last = tuple(c - sum(column) for column in zip(*prefix))
        if all(x in (0, 1) for x in last):
            yield (*prefix, bytes(last))


def all_matchings(vertices, k):
    if k == 0:
        yield ()
    elif len(vertices) >= 2 * k:
        i, *others = vertices
        yield from all_matchings(others, k)
        for j in others:
            for rest in all_matchings([v for v in others if v != j], k - 1):
                yield ((i, j), *rest)


class RegularTests(unittest.TestCase):
    def check_margins(self, rows, m, n, degree, targets):
        self.assertEqual(sum(row.copies for row in rows), m)
        self.assertTrue(all(len(bits) == n and sum(bits) == degree for bits, _ in rows))
        self.assertTrue(all(copies > 0 for _, copies in rows))
        self.assertEqual(
            [sum(bits[j] * copies for bits, copies in rows) for j in range(n)], targets,
        )
        spread = sum(min(x, m - x) for x in targets) + 2 * n
        budget = min(spread, m * min(degree, n - degree))
        c = ceil(Fraction(2 * n * m, budget))
        self.assertLessEqual(len(rows), 3 * c + (c + 1) * (m.bit_length() - 1))

    def test_all_integral_densities(self):
        for n in range(2, 28):
            for m in range(2, n + 1):
                for d in range(1, n):
                    if m * d % n == 0:
                        self.check_margins(regular(m, n, d), m, n, d, [m * d // n] * n)

    def test_coprime_example(self):
        seed = regular(1001, 1001, 499)
        self.check_margins(seed, 1001, 1001, 499, [499] * 1001)
        rows = [block.values for block in seed]
        self.assertEqual(len(rows), 23)
        self.assertEqual(signatures(sorted(set(zip(*rows))))[0], 23)

    def test_all_margin_profiles(self):
        # Permuting the columns is immaterial for feasibility. Include
        # endpoints, wide spreads and ties in the balanced rounding.
        seen = 0
        for m in range(1, 13):
            for n in range(2, 7):
                for targets in combinations_with_replacement(range(m + 1), n):
                    d, remainder = divmod(sum(targets), m)
                    if remainder or not 0 < d < n:
                        continue
                    self.check_margins(complete(m, d, list(targets)), m, n, d, list(targets))
                    seen += 1
        self.assertEqual(seen, 7836)

    def test_widely_spread_columns(self):
        rng = Random(121)
        for m in (41, 77, 171, 1001, 10**10 + 33):
            for n in (10, 32, 96):
                columns = [0, m]
                for _ in range(n // 2 - 1):
                    x = rng.randrange(m + 1)
                    columns.extend([x, m - x])
                rng.shuffle(columns)
                self.check_margins(complete(m, n // 2, columns), m, n, n // 2, columns)
                height = m
                budget = sum(min(x, m - x) for x in columns) + 2 * n
                eta = min(Fraction(1, 2), Fraction(budget, m * n))
                bound = ceil(2 / eta)
                while height:
                    c, chosen = _split(height, n // 2, columns)
                    if height > 3 * bound:
                        self.assertLessEqual(c, bound + 1)
                    self.assertEqual(sum(chosen), c * (n // 2))
                    self.assertTrue(all((x - y) % 2 == 0 for x, y in zip(columns, chosen)))
                    self.assertLessEqual(sum(
                        abs(height * y - c * x) for x, y in zip(columns, chosen)
                    ), 2 * n * height)
                    columns = [(x - y) // 2 for x, y in zip(columns, chosen)]
                    height = (height - c) // 2
                    self.assertTrue(all(0 <= x <= height for x in columns))
                    self.assertGreaterEqual(
                        sum(min(x, height - x) for x in columns), (eta * height - 2) * n,
                    )

    def test_residual_completions(self):
        rng = Random(812)
        for height in [4, 13, 21, 67, 103, 1000, 100003, 10**10 + 33]:
            for n in (5, 11, 23, 40):
                for d in {1, n // 3, n // 2, n - 1}:
                    target, remainder = divmod(height * d, n)
                    columns = [target + (j < remainder) for j in range(n)]
                    if not remainder:
                        columns[:2] = [target - 1, target + 1]
                    rng.shuffle(columns)
                    self.check_margins(complete(height, d, columns), height, n, d, columns)

    def test_half_density_lower_bound(self):
        for m, n in [(4, 4), (4, 6), (4, 10), (6, 6)]:
            b = comb(n, n // 2)
            counts = rank_counts(m, n, n // 2)
            total = sum(c.total for c in counts.values())
            for k in range(1, m - 1):
                u = max(2, m - 2 * k)
                free = m - k - u
                prefixes = sum(c.total for c in rank_counts(u, n, n // 2).values())
                constructed = prefixes * b**free
                tail = sum(c.total for r, c in counts.items() if r <= m - k)
                self.assertLessEqual(total, constructed * b**k)
                self.assertLessEqual(constructed, tail)

    def test_every_switch_from_the_seeds(self):
        for m, n, d in [(6, 6, 3), (9, 12, 4), (12, 15, 10), (15, 15, 6), (12, 18, 9)]:
            initial = expand(regular(m, n, d))
            rank = signatures(initial)[0]
            end, moves = raise_to(initial, m)
            self.assertEqual(len(moves), m - rank)
            table = initial
            for move in moves:
                table = switch(table, move)
                rank += 1
                self.assertEqual(signatures(table)[0], rank)
            self.assertEqual(end, table)
            self.assertEqual(list(map(sum, table)), [d] * m)
            self.assertEqual(list(map(sum, zip(*table))), [m * d // n] * n)

    def test_exception_and_irregular_case(self):
        seed = expand(regular(4, 4, 2))
        deficient, moves = raise_to(seed, 3)
        self.assertEqual(len(moves), 1)
        with self.assertRaisesRegex(ValueError, "exception"):
            raise_to(deficient, 4)
        with self.assertRaises(ValueError):
            raise_to([bytes([0, 1]), bytes([0, 0])], 2)

    def test_square_diagonal_and_permanent(self):
        for d in (1, 2, 3):
            for table in enumerate_tables(4, 4, d):
                order = zero_diagonal(table)
                self.assertEqual(sorted(order), list(range(4)))
                permuted = tuple(bytes(row[j] for j in order) for row in table)
                self.assertTrue(all(permuted[i][i] == 0 for i in range(4)))
                rank = len(pivots(permuted, 4, 4, 101)[0])
                self.assertEqual(rank, signatures(table)[0])
                count = sum(all(table[i][j] == 0 for i, j in enumerate(p))
                            for p in permutations(range(4)))
                z = 4 - d
                self.assertGreaterEqual(count, Fraction(z, 4)**4 * factorial(4))
                self.assertLessEqual(count**z, factorial(z)**4)

    def test_augmented_paths(self):
        for n, d in [(6, 3), (20, 19), (25, 13), (45, 30)]:
            table = expand(regular(n, n, d))
            order = zero_diagonal(table)
            self.assertEqual(sorted(order), list(range(n)))
            self.assertTrue(all(table[i][j] == 0 for i, j in enumerate(order)))

    def test_enumerated_matchings(self):
        for m, n, d in [(3, 6, 2), (4, 4, 2), (4, 6, 3), (4, 8, 2), (4, 8, 6)]:
            for k in range(1, m // 2 + 1):
                matchings = list(all_matchings(range(m), k))
                total = 0
                counts = Counter()
                for table in enumerate_tables(m, n, d):
                    total += 1
                    for matching in matchings:
                        equal = 0
                        for i, j in matching:
                            if table[i] == table[j]:
                                equal += 1
                            elif not all(a != b for a, b in zip(table[i], table[j])):
                                break
                        else:
                            counts[equal] += 1
                actual, by_equal = matching_counts(m, n, d, k)
                self.assertEqual(actual, total)
                self.assertEqual(counts, Counter(by_equal))

    def test_pair_consistency(self):
        for n, d in [(4, 2), (6, 3), (6, 2), (8, 4)]:
            total, counts = matching_counts(n, n, d, 1)
            equal, complement = scaled(n, d)
            self.assertAlmostEqual(counts[1] * comb(n, d) / (total * comb(n, 2)), equal)
            if complement is not None:
                self.assertAlmostEqual(counts[0] * comb(n, d) / (total * comb(n, 2)), complement)

    def test_bad_margins_and_requests(self):
        for call in [
            lambda: complete(6, 2, [0, -1, 6, 7]),
            lambda: complete(6, 2, [0, 0, 5, 6]),
            lambda: regular(7, 8, 3),
            lambda: regular(8, 8, 0),
            lambda: matching_counts(4, 4, 2, 3),
            lambda: zero_diagonal(expand(regular(4, 8, 4))),
            lambda: raise_to(expand(regular(4, 8, 4)), 1),
        ]:
            with self.assertRaises(ValueError):
                call()


if __name__ == "__main__":
    unittest.main()
