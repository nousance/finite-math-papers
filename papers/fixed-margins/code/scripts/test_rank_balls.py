"""Independent small checks of the regular rank balls and packing search."""

from collections import Counter
from itertools import combinations, product
import unittest

from rank_balls import difference_rank, graphs, largest_packing, tables


def minor_rank(x, y):
    """At order four the final row and column follow from zero margins."""
    a, b, c = [[s - t for s, t in zip(u[:3], v[:3])] for u, v in zip(x[:3], y[:3])]
    if sum(a[i]*(b[i-2]*c[i-1] - b[i-1]*c[i-2]) for i in range(3)):
        return 3
    for u, v in combinations((a, b, c), 2):
        if any(u[i]*v[j] != u[j]*v[i] for i, j in combinations(range(3), 2)):
            return 2
    return int(x != y)


def block(i, j, sign):
    """Insert the two-by-two signed block in the balanced sign basis."""
    u = ((1, 1, -1, -1), (1, -1, 1, -1), (1, -1, -1, 1))
    rows = zip(u[i], u[(i+1) % 3])
    cols = list(zip(u[j], u[(j+1) % 3]))
    return tuple(
        tuple((2 + sign*(a*(c+d) + b*(c-d))) // 4 for c, d in cols)
        for a, b in rows
    )


class RankBallTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.space = tables(4, 2)

    def test_rank_by_minors(self):
        for x, y in combinations(self.space, 2):
            self.assertEqual(difference_rank(x, y), minor_rank(x, y))

    def test_four(self):
        self.assertEqual(len(set(self.space)), 90)
        for r, fixed, sizes, maxima in (
            (1, 36, {(15, 17, 17): 72, (21, 25, 26): 18}, (18, 18, 18)),
            (2, 6, {(37, 57, 82): 18, (43, 57, 72): 72}, (6, 6, 3)),
        ):
            self.assertEqual(len({x[r+1:] for x in self.space}), fixed)
            edges = graphs(self.space, r)
            self.assertEqual(list(edges), ["rows", "either", "rank"])
            counts = Counter()
            for x, (rows, either, rank) in zip(self.space, zip(*edges.values())):
                self.assertEqual(rows & either, either)
                self.assertEqual(either & rank, rank)
                balls = tuple(90 - m.bit_count() for m in (rows, either, rank))
                self.assertEqual(sizes[balls], 72 if len(set(x)) == 4 else 18)
                counts[balls] += 1
            self.assertEqual(counts, sizes)
            for graph, expected in zip(edges.values(), maxima):
                chosen = largest_packing(graph)
                self.assertEqual(len(chosen), expected)
                for i, j in combinations(chosen, 2):
                    self.assertTrue(graph[i] & (1 << j))

    def test_explicit_optima(self):
        # At most 36 complementary visible row pairs, at least two per table.
        for x in self.space:
            self.assertGreaterEqual(sum(
                all(a != b for a, b in zip(u, v)) for u, v in combinations(x, 2)
            ), 2)
        for r, family in (
            (1, [block(i, j, s) for i, j, s in product(range(3), range(3), (-1, 1))]),
            (2, [block(i, i, 1) for i in range(3)]),
        ):
            self.assertTrue(set(family) <= set(self.space))
            for x, y in combinations(family, 2):
                self.assertGreater(minor_rank(x, y), r)
        circulants = [x for x in self.space if all(
            row == x[0][-i:] + x[0][:-i] for i, row in enumerate(x)
        )]
        self.assertEqual(len(circulants), 6)
        for x, y in combinations(circulants, 2):
            self.assertTrue(all(u != v for u, v in zip(x, y)))
            self.assertTrue(all(u != v for u, v in zip(zip(*x), zip(*y))))

    def test_all_five_vertex_graphs(self):
        pairs = list(combinations(range(5), 2))
        for mask in range(1 << len(pairs)):
            edges = [0] * 5
            for k, (i, j) in enumerate(pairs):
                if mask & (1 << k):
                    edges[i] |= 1 << j
                    edges[j] |= 1 << i
            brute = max(
                subset.bit_count() for subset in range(32)
                if all(not subset & (1 << i) or subset & ~(edges[i] | (1 << i)) == 0
                       for i in range(5))
            )
            self.assertEqual(len(largest_packing(edges)), brute)

    def test_limits(self):
        for n, d in ((2, 1), (4, 4), (5, 2)):
            with self.assertRaises(ValueError):
                tables(n, d)
        for r in (0, 3):
            with self.assertRaises(ValueError):
                graphs(self.space, r)


if __name__ == "__main__":
    unittest.main()
