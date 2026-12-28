"""Independent checks for the reconstruction and the sharp three-slot constants."""

import unittest
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import lcm, prod

from count_decoder import Decoder, comparison_bound, cutoff, missed_pair_probability, nearest_probability


def three_slot_vertices(pooled):
    """Maximise TV over signed tables with each reported TV at most one.

    Enumerate all vertex-defining independent constraints, without using the
    inequalities of the proof. Work in the five cells left after eliminating
    the last by the zero-mass equation. Complementing an event changes sign.
    """
    cells = [tuple(word.count(i) for i in range(3))
             for word in combinations_with_replacement(range(3), 2)]
    constraints = set()
    for i in range(3):
        events = [(a[i],) if pooled else (a[i], max(a), min(a)) for a in cells]
        options = sorted(set(events) - {events[-1]})
        for size in range(1, len(options) + 1):
            for subset in combinations(options, size):
                constraints.add(tuple(int(e in subset) for e in events[:-1]))
    # An event is a subset of the five retained cells. Each signed event
    # probability is in [-1, 1]. At a vertex five independent ones are tight.
    rows = sorted(constraints)
    sets = [[i for i, flag in enumerate(row) if flag] for row in rows]
    best = Fraction()
    vertices = set()
    for active in combinations(rows, 5):
        inv = inverse(active)
        if inv is None:
            continue
        scale = lcm(*(x.denominator for row in inv for x in row))
        columns = [[int(v * scale) for v in row] for row in inv]
        # Global sign reversal preserves all constraints and the objective.
        for rest in product((-1, 1), repeat=4):
            signs = (1,) + rest
            point = tuple(sum(x * y for x, y in zip(row, signs)) for row in columns)
            if any(abs(sum(point[i] for i in indices)) > scale for indices in sets):
                continue
            point += (-sum(point),)
            best = max(best, Fraction(sum(map(abs, point)), 2 * scale))
            normal = tuple(Fraction(x, scale) for x in point)
            vertices.add(max(normal, tuple(-v for v in normal)))
    return best, 2 * len(vertices)


def inverse(rows):
    n = len(rows)
    aug = [[Fraction(v) for v in row] + [Fraction(i == j) for j in range(n)]
           for i, row in enumerate(rows)]
    for j in range(n):
        pivot = next((i for i in range(j, n) if aug[i][j]), None)
        if pivot is None:
            return None
        aug[j], aug[pivot] = aug[pivot], aug[j]
        aug[j] = [x / aug[j][j] for x in aug[j]]
        for i in range(n):
            if i != j and aug[i][j]:
                aug[i] = [u - aug[i][j] * v for u, v in zip(aug[i], aug[j])]
    return [row[n:] for row in aug]


def forward(counts, m, b, pooled):
    tables = {}
    for block in combinations(range(m), b):
        table = Counter()
        for a, p in counts.items():
            inside = tuple(sorted(a[i] for i in block))
            if pooled:
                inside = (sum(inside),)
            outside = tuple(a[j] for j in range(m) if j not in block)
            table[outside, inside] += p
        tables[block] = table
    return tables


def full_law(types, n):
    """Enumerate ordered trials rather than expanding a generating function."""
    m = len(types[0])
    table = defaultdict(Fraction)
    for p in types:
        for word in product(range(m), repeat=n):
            table[tuple(word.count(i) for i in range(m))] += prod(p[i] for i in word) / len(types)
    return table


class TestDecoder(unittest.TestCase):
    def test_recover_every_basis_vector(self):
        for m, b, n in [(3, 2, 0), (3, 2, 2), (4, 2, 3), (4, 2, 5), (5, 3, 3), (6, 4, 2)]:
            for pooled in (False, True):
                dec = Decoder(m, b, n, pooled=pooled)
                for word in combinations_with_replacement(range(m), n):
                    a = tuple(word.count(i) for i in range(m))
                    result = dec.decode(forward({a: 1}, m, b, pooled))
                    self.assertEqual({v: w for v, w in result.items() if w}, {a: 1})

    def test_independent_trials(self):
        types = [tuple(Fraction(i, 10) for i in p) for p in ((4, 3, 2, 1), (0, 1, 8, 1))]
        table = full_law(types, 5)
        self.assertEqual(sum(table.values()), 1)
        for pooled in (False, True):
            dec = Decoder(4, 2, 5, pooled=pooled)
            self.assertEqual(dec.report(table), forward(table, 4, 2, pooled))
            self.assertEqual(dec.decode(dec.report(table)), table)

    def test_failure_at_cutoff(self):
        from itertools import permutations
        sides = ([], [])
        for perm in permutations(range(3)):
            parity = sum(a > b for a, b in combinations(perm, 2)) % 2
            sides[parity].append(tuple(Fraction(i, 3) for i in perm))
        for n in (3, 4):
            x, y = (full_law(side, n) for side in sides)
            self.assertNotEqual(x, y)
            for pooled in (False, True):
                self.assertEqual(forward(x, 3, 2, pooled), forward(y, 3, 2, pooled))
                with self.assertRaises(ValueError):
                    Decoder(3, 2, n, pooled=pooled)

    def test_random_coverage(self):
        for m, b, n in [(3, 2, 3), (4, 2, 3), (4, 3, 4), (6, 4, 3)]:
            blocks = [set(block) for block in combinations(range(m), b)]
            misses = sum(len(set.intersection(*chosen)) >= 2 for chosen in product(blocks, repeat=n))
            self.assertEqual(missed_pair_probability(m, b, n), Fraction(misses, len(blocks) ** n))
        self.assertEqual(missed_pair_probability(4, 2, 5), Fraction(1, 6 ** 4))
        with self.assertRaises(ValueError):
            missed_pair_probability(4, 2, 0)

    def test_matrix_cost(self):
        self.assertEqual(cutoff(5, 3), 4)
        self.assertEqual(Decoder(4, 2, 3).error_bound(), 6)
        self.assertEqual(Decoder(4, 2, 3, pooled=True).error_bound(), 10)

    def test_extreme_tables(self):
        for pooled, expected in [(False, Fraction(5, 3)), (True, Fraction(5, 2))]:
            maximum, size = three_slot_vertices(pooled)
            self.assertEqual(maximum, expected)
            self.assertGreater(size, 0)

    def test_sharpness_witnesses(self):
        for pooled, x, y, den, expected in [
            (False, (-2, 1, 2), (1, -2, 2), 3, Fraction(5, 3)),
            (True, (2, 1, -2), (-1, -1, 3), 2, Fraction(5, 2)),
        ]:
            table = {}
            for i in range(3):
                table[tuple(2 * int(i == j) for j in range(3))] = Fraction(-x[i], den)
                table[tuple(int(i != j) for j in range(3))] = Fraction(y[i], den)
            self.assertEqual(sum(table.values()), 0)
            self.assertEqual(sum(map(abs, table.values())), 2 * expected)
            reported = forward(table, 3, 2, pooled)
            self.assertEqual(max(sum(map(abs, t.values())) for t in reported.values()), 2)

    def test_noisy_recovery(self):
        dec = Decoder(4, 2, 3, pooled=True)
        tables = dec.report({(2, 0, 1, 0): 1})
        tables[0, 1] = {((0, 0), (3,)): 1}
        raw = dec.decode(tables)
        self.assertLess(min(raw.values()), 0)
        fit = nearest_probability(raw)
        self.assertGreaterEqual(min(fit.values()), 0)
        self.assertEqual(sum(fit.values()), 1)
        self.assertEqual(nearest_probability({1: -1, 2: -3}), {1: Fraction(1, 2), 2: Fraction(1, 2)})

    def test_reject_bad_inputs(self):
        with self.assertRaises(ValueError):
            cutoff(4, 4)
        dec = Decoder(4, 2, 3)
        with self.assertRaises(ValueError):
            dec.decode({})
        with self.assertRaises(ValueError):
            dec.report({(1, 2, 3): 4})
        with self.assertRaises(ValueError):
            dec.decode(Decoder(4, 2, 3, pooled=True).report({}))
        with self.assertRaises(ValueError):
            nearest_probability({})

    def test_comparison_constants(self):
        self.assertEqual(comparison_bound(4, 2, 2, 3), 4 ** 3 * 25 ** 63)
        self.assertEqual(comparison_bound(4, 2, 2, 3, at_threshold=10), 10)
        self.assertEqual(comparison_bound(4, 2, 2, 4, at_threshold=10), 650)
        self.assertEqual(comparison_bound(3, 2, 1, 3, arbitrary=True, at_threshold=Fraction(5, 2)),
                         Fraction(125, 2))
        for h, n in [(1, 1), (3, 9), (0, 5)]:
            with self.assertRaises(ValueError):
                comparison_bound(3, 2, h, n, arbitrary=True)


if __name__ == "__main__":
    unittest.main()
