"""Independent checks for inverse queries in the binary products paper."""

from collections import Counter
from itertools import combinations, product
import unittest

from binary_pairs import maximal_pairs
from frontier import balanced, coordinates, estimate, optimum, polytope


def evaluate(m, word):
    if m == 0:
        return 1, 1
    # Classify each nonempty subset by its earliest vertex. All later
    # vertices in a clique are U, and those in a stable set are I.
    letters = "I" + word
    return tuple(1 + sum(1 << letters[j + 1:].count(c) for j in range(m)) for c in "UI")


def subsets(m, edges):
    def count(allowed):
        return sum(all((i, j) in allowed for i, j in edges if s >> i & 1 and s >> j & 1)
                   for s in range(1 << m))

    for mask in range(1 << len(edges)):
        allowed = {e for i, e in enumerate(edges) if mask >> i & 1}
        yield count(allowed), count(set(edges) - allowed)


def prism_or_bipyramid(points, duplicate):
    if duplicate:
        return {p + (s,) for p in points for s in (-1, 1)}
    zero = (0,) * len(next(iter(points)))
    return {p + (0,) for p in points} | {zero + (-1,), zero + (1,)}


def graph_access(m, word, x):
    """Re-evaluate a word as a graph and count one family from actual edges."""
    letters = "I" + word
    return sum(all(letters[j] == x for i, j in combinations(range(m), 2)
                   if s >> i & 1 and s >> j & 1) for s in range(1 << m))


class FrontierChecks(unittest.TestCase):
    def test_graphs(self):
        for m in range(6):
            pairs = list(subsets(m, list(combinations(range(m), 2))))
            for minimum in range((1 << m) + 1):
                ob = optimum(m, minimum)
                self.assertEqual((ob.b, ob.a), max((b, a) for a, b in pairs if a >= minimum))
                self.assertEqual((ob.a, ob.b), evaluate(m, ob.word))
                self.assertEqual(ob.a, graph_access(m, ob.word, "U"))
                self.assertEqual(ob.b, graph_access(m, ob.word, "I"))
            self.assertIsNone(optimum(m, (1 << m) + 1))

    def test_multiplicity_by_all_words(self):
        for m in range(1, 15):
            counts = Counter(evaluate(m, "".join(w)) for w in product("UI", repeat=m - 1))
            for a, b in maximal_pairs(m):
                winner = optimum(m, a)
                self.assertEqual((a, b), (winner.a, winner.b))
                self.assertEqual(winner.classes, counts[a, b])
                self.assertEqual((a, b), evaluate(m, winner.word))

    def test_all_quotas(self):
        for m in range(1, 12):
            front = maximal_pairs(m)
            for x in range(1, (1 << m) + 1):
                ob = optimum(m, x)
                self.assertEqual((ob.b, ob.a), max((b, a) for a, b in front if a >= x))
            w = balanced(m)
            self.assertEqual(min(w.a, w.b), max(map(min, front)))

    def test_dual_and_tie(self):
        for d in (1, 2, 5, 13, 18):
            for x in (1, d + 1, 1 << d, (1 << d) - 1, 1 << (d // 2)):
                a = polytope(d, vertices=x)
                b = polytope(d, facets=x)
                self.assertEqual(a.dual(), b)
                self.assertGreaterEqual(a.a, x)
        for q in (36895, 36896):
            p = polytope(26, vertices=q)
            self.assertEqual((p.a, p.b, p.classes), (36896, 36896, 2))
            self.assertNotEqual(p.word, p.dual().word)
            self.assertEqual(evaluate(25, p.word), (18448, 18448))
            self.assertEqual(evaluate(25, p.dual().word), (18448, 18448))
        self.assertLess(polytope(26, vertices=36897).b, 36896)

    def test_indexed_geometry(self):
        for d in range(1, 8):
            for extra in product("IU", repeat=max(0, d - 2)):
                word = "".join(extra)
                vertices = normals = {(-1,), (1,)}
                for letter in ("U" if d > 1 else "") + word:
                    vertices = prism_or_bipyramid(vertices, letter == "U")
                    normals = prism_or_bipyramid(normals, letter == "I")
                a, b = evaluate(d - 1, word)
                self.assertEqual(vertices, {tuple(coordinates(d, word, i)) for i in range(2 * a)})
                self.assertEqual(normals, {tuple(coordinates(d, word, i, facet=True)) for i in range(2 * b)})
                self.assertEqual({sum(u * v for u, v in zip(x, y)) for x in vertices for y in normals},
                                 {-1, 1})

    def test_invalid(self):
        self.assertIsNone(polytope(6, vertices=65))
        for func in (lambda: optimum(-1, 1), lambda: optimum(2, -1),
                     lambda: polytope(2), lambda: polytope(2, vertices=4, facets=4),
                     lambda: coordinates(4, "IU", 12), lambda: coordinates(2, "I", 0),
                     lambda: coordinates(3, "F", 0), lambda: estimate(4095)):
            with self.assertRaises(ValueError):
                func()

    def test_approximation_family(self):
        for m in (4096, 4097, 8191, 10000, 65536):
            runs, a, b, upper = estimate(m)
            self.assertEqual(sum(runs), m)
            x = y = 1
            for i, length in enumerate(runs):
                if i % 2:
                    x, y = x << length, y + length
                else:
                    x, y = x + length, y << length
            self.assertEqual((a, b), (x, y))
            value = min(a, b)
            self.assertGreaterEqual(upper, value)
            self.assertLessEqual((upper - value) << (m // 100), value * m)
            self.assertGreaterEqual(4 * value * value, m << m)

    def test_crossing_by_direct_enumeration(self):
        for m in (4096, 4097, 6274):
            _, a, b, _ = estimate(m)
            h = ((m << (m - 1)).bit_length() - 1) // 2
            value = 0
            for s in range(h - 1, h + 2):
                r = m - s
                for t in range(1, s + 1):
                    left = (s + t + 2) << (r - 1)
                    right = (1 << s) + (1 << (s - t)) + r - 1
                    value = max(value, min(left, right))
                value = max(value, min((s + 7) << (r - 2), (1 << (s + 1)) + r - 2))
            self.assertEqual(value, min(a, b))


if __name__ == "__main__":
    unittest.main()
