"""Check finite vertex budgets and exact linear sections constructed from them."""

from itertools import combinations_with_replacement
from pathlib import Path
from random import Random
from subprocess import check_output
import sys
from unittest import TestCase, main

from clique_blocks import graph, total
from clique_interval import coordinates, schedule
from section_count import count_section


def budget(z):
    """Check the integer sufficient conditions, independently of the planner."""
    n, m, blocks = schedule(z)
    if not blocks:
        assert m == 0 and n == 2 * z
        return n
    assert 0 < m < z
    places = 0
    vertices = z - 1
    limit = 1 << (z - 1)
    for a, ell, t, g in blocks:
        assert a == places and 0 <= g <= a and t > 0 and 0 <= ell < 2**g
        width = 2**ell
        offset = a - g + (t - 1) * width
        assert offset + sum(2**j for j in range(ell)) + 2 * g + width <= m
        places += t * width
        vertices += ell + 2 * g + t
        # Whole-block bound, including all partial addresses. The empty
        # outside choice has already been counted in the enlarged core.
        choices = (1 + t) * 2 ** (ell + 2 * g) - 1
        limit -= choices * 2**m
    assert places <= m and limit >= 0
    assert vertices + (z - places) + 2 <= n
    return n


class Schedule(TestCase):
    def test_thirteen_vertices(self):
        """The examples in sections 6 and 8 of the paper."""
        blocks = [(0, 0, 1, 0), (1, 1, 2, 1)]
        counts = [total(graph(7, blocks, word)) for word in range(32)]
        self.assertEqual(len(graph(7, blocks, 0)), 13)
        self.assertEqual((counts[0], counts[2]), (396, 414))
        self.assertEqual(len({c % 32 for c in counts}), 32)
        self.assertIn(586, counts)
        self.assertEqual(586 - 2**7 + 2**9, 970)

    def test_cover(self):
        print("dimension, e with all positive section sizes below 2^e, largest required order")
        costs = [budget(z) for z in range(1025)]
        for k, e in [(128, 68), (256, 161), (512, 382), (1024, 869), (1153, 997), (1178, 1025)]:
            required = max(costs[:e])
            self.assertLessEqual(required, k)
            if e < len(costs):
                self.assertGreater(costs[e], k)
            print(k, e, required)

    def test_direct_verifier(self):
        rng = Random(31)
        for k in range(10):
            options = list(combinations_with_replacement(range(k), 2))
            for _ in range(20):
                pairs = [p for p in options if not rng.randrange(4)]
                direct = sum(
                    all(((x >> i) & 1) + ((x >> j) & 1) <= 1 for i, j in pairs)
                    for x in range(1 << k)
                )
                self.assertEqual(count_section(k, pairs), direct)
        with self.assertRaises(ValueError):
            count_section(2, [(0, 2)])

    def test_greedy_examples(self):
        print("digits in base two, dimension, ambient dimension, target recovered from edge sums")
        for z in [64, 119, 128, 160]:
            k = budget(z)
            target = 2**z + Random(z).getrandbits(z)
            pairs = list(coordinates(k, target))
            recovered = count_section(k, pairs)
            self.assertEqual(recovered, target)
            print(z + 1, k, k + len(pairs), recovered)

    def test_small_targets(self):
        for k in range(1, 15):
            for y in range(1, max(k + 1, 1 << (k // 2 + 1))):
                self.assertEqual(count_section(k, coordinates(k, y)), y)

    def test_large_section(self):
        # The second process receives no blocks, word, graph or target.
        root = Path(__file__).resolve().parent
        mapping = check_output([sys.executable, root / "clique_interval.py"])
        recovered = int(check_output([sys.executable, root / "section_count.py"], input=mapping))
        k, *pairs = mapping.splitlines()
        self.assertEqual((int(k), len(pairs), recovered), (1153, 27704, 10**300 + 2026))
        self.assertEqual(len(set(pairs)), len(pairs))
        print("large witness, dimension, extra outputs, ambient dimension, recovered point count")
        print(int(k), len(pairs), int(k) + len(pairs), recovered)


if __name__ == "__main__":
    main()
