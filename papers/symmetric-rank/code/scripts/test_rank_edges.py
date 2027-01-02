"""Exact checks of the graph decoder in the prescribed-counts companion."""

from itertools import combinations, product
from math import comb
import unittest

from entry_counts import guaranteed, plan
from rank_edges import count, dimensions, graph, unrank
from test_entry_counts import determinant_rank


class GraphTests(unittest.TestCase):
    def check_output(self, s, rows):
        self.assertEqual(len(rows), s.n)
        self.assertEqual(sum(map(sum, rows)), 2*s.edges)
        self.assertEqual(tuple(zip(*rows)), tuple(map(tuple, rows)))
        for i, row in enumerate(rows):
            self.assertTrue(set(row) <= {0, 1})
            self.assertEqual(row[i], 0)
        self.assertEqual(determinant_rank(rows), s.rank)

    def test_unrank(self):
        for n in range(9):
            for ones in range(n+1):
                expected = [bits for bits in product(range(2), repeat=n) if sum(bits) == ones]
                self.assertEqual([tuple(unrank(n, ones, i)) for i in range(len(expected))], expected)

    def test_all_graphs(self):
        # Internal cycle of size 3 or 5, incident bits with and without the leaf.
        for n, t, w, incident in ((7, 7, 1, False), (9, 9, 1, False),
                                  (7, 6, 1, True), (8, 8, 0, True)):
            total = 0
            for m in range(comb(n, 2)+1):
                s = plan(n, t, m, w, hubs=incident, h=2)
                images = {graph(s, i) for i in range(count(s))}
                self.assertEqual(len(images), count(s))
                total += len(images)
                for x in images:
                    self.check_output(s, x)
            self.assertGreater(total, 0)

    def test_internal_partial_joins(self):
        for t in range(8, 15):
            touched = set()
            for m in range(comb(16, 2)+1):
                s = plan(16, t, m, 1, h=3)
                if not count(s) or s.joined in touched:
                    continue
                touched.add(s.joined)
                for i in (0, count(s)//2, count(s)-1):
                    self.check_output(s, graph(s, i))
            self.assertTrue(touched)
            if t >= 10:
                self.assertTrue(any(0 < j < t-5 for j in touched))

    def test_rank_sixty(self):
        s = plan(100, 60, 1485, 0, hubs=True, h=2)
        self.assertEqual(s.parts, (67, 4))
        self.assertEqual(dimensions(s), (2407, 1188))
        self.assertEqual(count(s), comb(2407, 1188))
        self.assertGreater(count(s), 2**2400)
        rows = [graph(s, i) for i in (0, 12345, count(s)//2, count(s)-1)]
        for x in rows:
            self.check_output(s, x)
        self.assertTrue(all(x != y for x, y in combinations(rows, 2)))
        # The unpaired count rules out dependence of any nonempty set of
        # active rows modulo two, after subtracting part representatives.
        bound = comb(2465, 1217) - (2**29-1) * 2**(2465-69)
        self.assertGreater(bound, 2**2458)
        self.assertGreater(guaranteed(s), 2**2458)

    def test_invalid_family_and_indices(self):
        for s in (plan(9, 7, 15, 0, h=2), plan(9, 8, 16, 2, h=2),
                  plan(8, 6, 10, 1, h=2)):
            with self.assertRaises(ValueError):
                count(s)
        s = plan(9, 9, 30, 1, h=2)
        for i in (-1, count(s)):
            with self.assertRaises(ValueError):
                graph(s, i)
        with self.assertRaises(ValueError):
            graph(plan(12, 10, 0, 1, h=3), 0)


if __name__ == "__main__":
    unittest.main()
