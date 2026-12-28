"""Exact checks for the size rule without a triangle assumption."""

from collections import Counter
from itertools import combinations
from random import Random
import sys
import unittest

from frontier import balanced, basic_rows, optimum
from parity_witness import certificate, factor, graph_witness


def integral_pivots(table):
    """Eliminate over the integers, using odd pivots first.

    At a stage where all residual entries are even, divide *all* entries
    by two and continue. Odd row multipliers are units modulo each power
    of two. This computes both low layers without either graph or code.
    """
    rows = [list(row) for row in table]
    layers = Counter()
    depth = 0
    while rows and any(any(r) for r in rows):
        pair = next(((i, j) for i, row in enumerate(rows)
                     for j, x in enumerate(row) if x % 2), None)
        if pair is None:
            rows = [[x // 2 for x in row] for row in rows]
            depth += 1
            continue
        i, j = pair
        row = rows.pop(i)
        rows = [[row[j] * a - r[j] * b for a, b in zip(r, row)] for r in rows]
        layers[depth] += 1
    return layers[0], layers[1], sum(layers.values())


def counts(n, edges):
    # Direct subset test on the graph and its complement.
    pairs = {frozenset(e) for e in edges}
    masks = [sum(1 << i for i in e) for e in pairs]
    complement = [sum(1 << i for i in e) for e in combinations(range(n), 2)
                  if frozenset(e) not in pairs]
    return tuple(sum(not any(s & edge == edge for edge in forbidden) for s in range(1 << n))
                 for forbidden in (complement, masks))


def audit(table, reverse=False):
    record = certificate(table, reverse)
    ell, carry, m = integral_pivots(table)
    if (ell, carry, m) != (record["rank_mod_2"], record["carry_rank"], record["real_rank"]):
        raise AssertionError(("ranks", table, record))
    a = len(set(map(tuple, table)) | {(0,) * len(table[0])})
    b = len(set(zip(*table)) | {(0,) * len(table)})
    if record["augmented_shape"] != (a, b):
        raise AssertionError(("distinct types", table, record))
    c, i = counts(m, record["edges"])
    lower_a = a + (m - ell if reverse else 0)
    lower_b = b + (0 if reverse else m - ell)
    if c < lower_a or i < lower_b:
        raise AssertionError(("graph witness", table, record, c, i))
    if optimum(m, a).b < b:
        raise AssertionError(("direct optimization", table, record))
    return ell, carry, m, len(record["shared"])


def square_tables(n):
    for integer in range(1 << (n * n)):
        yield [tuple((integer >> (i * n + j)) & 1 for j in range(n)) for i in range(n)]


class ParityWitnessChecks(unittest.TestCase):
    def test_exhaustive_small(self):
        for n in range(1, 4):
            for table in square_tables(n):
                audit(table)
                audit(table, True)

    def test_label_reconstruction(self):
        rng = Random(198)
        for _ in range(200):
            rows = sorted({0} | {rng.randrange(1024) for _ in range(12)})
            labels, columns, _ = factor(rows)
            got = {tuple((x & y).bit_count() % 2 for x in labels) for y in columns}
            want = {tuple((z >> i) & 1 for z in rows) for i in range(10)} | {(0,) * len(rows)}
            self.assertEqual(got, want)

    def test_random_and_rectangular(self):
        rng = Random(22041)
        for height in range(1, 10):
            for width in range(1, 11):
                for _ in range(6):
                    table = [[rng.randrange(2) for _ in range(width)] for _ in range(height)]
                    audit(table)
                    audit(table, True)

    def test_carry_and_unused_places(self):
        for d in (2, 3):
            table = [[(x & y).bit_count() % 2 for y in range(1 << d)] for x in range(1 << d)]
            self.assertEqual(audit(table), (d, d * (d - 1) // 2, (1 << d) - 1, d * (d - 1) // 2))
        triangle = [[0, 1, 1], [1, 0, 1], [1, 1, 0]]
        self.assertEqual(audit(triangle), (2, 1, 3, 1))
        self.assertEqual(audit([[0]]), (0, 0, 0, 0))

    def test_every_edge_replacement_order_four(self):
        pairs = list(combinations(range(4), 2))
        graphs = [{e for i, e in enumerate(pairs) if bits >> i & 1} for bits in range(64)]
        for left in graphs:
            target, _ = counts(4, left)
            for right in graphs:
                n = 4 + len(left & right)
                answer = graph_witness(4, n, left, right)
                a, b = counts(n, answer)
                self.assertEqual(a, target)
                self.assertGreaterEqual(b, counts(4, right)[0] + n - 4)

    def test_realized_squares(self):
        for m in range(1, 11):
            p = balanced(m)
            edges = {(i, j) for i, j in combinations(range(m), 2) if p.word[j - 1] == "U"}
            families = []
            for flag in (True, False):
                sets = [1 << i for i in range(m)]
                for x in range(1, 1 << m):
                    if x.bit_count() < 2:
                        continue
                    if all(((i, j) in edges) == flag for i, j in combinations(range(m), 2)
                           if x >> i & 1 and x >> j & 1):
                        sets.append(x)
                families.append(sets[:min(p.a, p.b) - 1])
            table = [[(x & y).bit_count() for y in families[1]] for x in families[0]]
            self.assertEqual(audit(table), (m, 0, m, 0))

    def test_construction_for_all_small_shapes(self):
        from binary_pairs import maximal_pairs

        for m in range(1, 6):
            frontier = maximal_pairs(m)
            for a in range(m, (1 << m) + 1):
                for b in range(m, (1 << m) + 1):
                    if any(c > a and d > b for c, d in frontier):
                        table = list(basic_rows(m, a, b))
                        self.assertEqual((len(table), len(table[0])), (a, b))
                        self.assertEqual(audit(table), (m, 0, m, 0))
                    else:
                        with self.assertRaises(ValueError):
                            list(basic_rows(m, a, b))

    def test_bad_input(self):
        for table in ([], [[]], [[0], [1, 1]], [[2]], [[True]]):
            with self.assertRaises(ValueError):
                certificate(table)


if __name__ == "__main__":
    if sys.argv[1:] == ["--census"]:
        profile = Counter(audit(table) for table in square_tables(4))
        print("rank mod 2, carry rank, real rank, shared pivots, number of matrices")
        for key, count in sorted(profile.items()):
            print(*key, count)
    else:
        unittest.main()
