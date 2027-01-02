"""Independent checks of prescribed counts and simultaneous rank witnesses."""

from fractions import Fraction
from itertools import combinations, product
from math import comb, log2
import unittest

from entry_counts import allocate, core_edges, entropy, guaranteed, plan, prediction, realize, reserve, witness


def determinant_rank(matrix):
    """Rational row operations independent of the integer elimination in the program."""
    rows = [list(map(Fraction, row)) for row in matrix]
    k = 0
    for j in range(len(rows[0]) if rows else 0):
        pivot = next((i for i in range(k, len(rows)) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[k], rows[pivot] = rows[pivot], rows[k]
        for i in range(k+1, len(rows)):
            if rows[i][j]:
                t = rows[i][j] / rows[k][j]
                rows[i] = [a - t*b for a, b in zip(rows[i], rows[k], strict=True)]
        k += 1
    return k


def adjacency(n, edges):
    matrix = [[0]*n for _ in range(n)]
    for i, j in edges:
        matrix[i][j] = matrix[j][i] = 1
    return matrix


class CountsTests(unittest.TestCase):
    def test_entropy_allocation(self):
        for caps in product(range(4), repeat=3):
            for total in range(sum(caps)+1):
                x = allocate(caps, total)
                self.assertEqual(sum(x), total)
                self.assertTrue(all(0 <= u <= v for u, v in zip(x, caps)))
                for y in product(*(range(c+1) for c in caps)):
                    if sum(y) == total:
                        self.assertLessEqual(entropy(y), entropy(x)+1e-12)
        self.assertEqual(allocate((1, 7, 9), 10), (1, Fraction(9, 2), Fraction(9, 2)))
        self.assertEqual(prediction(100, 60, (1500, 500, 2950))[0], (1025, 500, 1025))
        for counts in ((0, 1), (4000, 5), (-1, 4951)):
            with self.assertRaises(ValueError):
                prediction(100, 60, counts)

    def test_density_plateau(self):
        g = Fraction(51, 100)
        H = entropy((1, 9))
        low = float(g)*entropy((10, 41))
        self.assertAlmostEqual(low, 0.36415, places=5)
        self.assertAlmostEqual(H - low, 0.10485, places=5)
        for n in (12, 25, 40):
            N = comb(n, 2)
            for t in range(2, n+1):
                f = min(Fraction(N), max(Fraction(t*t, 2), n*Fraction(t, 2)-Fraction(t*t, 8)))
                for m in (0, 1, N//7, N//2, N-1, N):
                    _, result = prediction(n, t, (m, N-m))
                    u = min(Fraction(1, 2), m/f, (N-m)/f)
                    self.assertAlmostEqual(result, float(f)*entropy((u, 1-u)))
                    self.assertAlmostEqual(result, prediction(n, t, (N-m, m))[1])

    def test_adjustment(self):
        for w in range(1, 9):
            for m in range(w, w*w+1):
                edges = reserve(0, w, m)
                self.assertEqual(len(set(edges)), m)
                self.assertEqual(determinant_rank(adjacency(2*w, edges)), 2*w)
            for m in (w-1, w*w+1):
                with self.assertRaises(ValueError):
                    reserve(0, w, m)

    def test_every_assignment(self):
        # Compare the guaranteed counts with *all* fillings of several
        # small cores. Compute the final rank again using rational arithmetic.
        positive = 0
        for n, t, w, hubs, h in ((7, 7, 1, False, 2), (8, 8, 1, False, 2),
                                (8, 6, 1, True, 2), (9, 7, 1, True, 3),
                                (10, 9, 2, False, 2), (8, 4, 0, True, 2)):
            for m in range(comb(n, 2)+1):
                s = plan(n, t, m, w, hubs=hubs, h=h)
                fixed, free = core_edges(s)
                self.assertEqual((len(fixed), len(free)), (s.forced, s.free))
                self.assertEqual(len(set(fixed + free)), s.forced+s.free)
                successes = 0
                for bits in product((0, 1), repeat=s.free):
                    result = realize(s, bits)
                    if result is not None:
                        self.check_witness(s, result)
                        successes += 1
                count = guaranteed(s)
                self.assertLessEqual(count, successes)
                positive += count > 0
        self.assertGreater(positive, 0)

    def check_witness(self, s, result):
        self.assertIsNotNone(result)
        self.assertEqual(len(result), s.n)
        self.assertTrue(all(len(row) == s.n and row[i] == 0 for i, row in enumerate(result)))
        for i, j in combinations(range(s.n), 2):
            self.assertIn(result[i][j], (0, 1))
            self.assertEqual(result[i][j], result[j][i])
        self.assertEqual(sum(map(sum, result)), 2*s.edges)
        self.assertEqual(determinant_rank(result), s.rank)

    def test_paper_example(self):
        s = plan(100, 60, 1485, 0, hubs=True, h=4)
        self.assertEqual(s.parts, (68, 2, 1, 1))
        self.assertEqual(s.window, (1208, 1208))
        alpha = Fraction(1208, 2394)
        failure = sum(alpha**j for j in range(41, 69))
        one = alpha**1208 * (1-alpha)**1186
        union_bound = comb(2394, 1208) - failure/one
        self.assertGreater(union_bound, 2**2387)
        self.assertGreaterEqual(guaranteed(s), union_bound)
        self.assertEqual(int(log2(guaranteed(s))), 2387)
        self.check_witness(s, witness(s, 5000, 2026))

    def test_full_joins_and_hubs(self):
        for n, t, m, w, hubs in ((32, 25, 232, 4, False), (32, 25, 148, 5, True),
                                  (100, 60, 495, 9, True)):
            s = plan(n, t, m, w, hubs=hubs, h=4 if n == 100 else None)
            self.check_witness(s, witness(s, 500, 2026))
        self.assertIsNone(witness(plan(16, 8, 0, 1), 5, 2026))
        self.assertEqual(guaranteed(plan(16, 8, 0, 1)), 0)

    def test_short_completion(self):
        # Symmetric {1,2}: both d=2c and d != 2c, with both diagonal conventions.
        for n in range(1, 5):
            for free, c, u in product((False, True), (1, 2), (3, 4)):
                d = 3-c
                for entries in product((1, 2), repeat=comb(n, 2)):
                    old = [[d if free else 0 for _ in range(n)] for _ in range(n)]
                    for (i, j), x in zip(combinations(range(n), 2), entries, strict=True):
                        old[i][j] = old[j][i] = x
                    h = determinant_rank([[v-c for v in row] + [c] for row in old])
                    attained = []
                    for alternative in (False, True):
                        block = [[d if i == j else c for j in range(u)] for i in range(u)]
                        if not free:
                            for i in range(u):
                                block[i][i] = 0
                        if alternative and free:
                            block[0][0], block[0][1], block[1][0] = c, d, d
                        elif alternative:
                            for i, j in combinations(range(3 if d == 2*c else 2), 2):
                                block[i][j] = block[j][i] = d
                        joined = [row + [c]*u for row in old] + [[c]*n + row for row in block]
                        attained.append(determinant_rank(joined))
                    self.assertEqual(max(attained), h+u)

    def test_primitive_examples(self):
        # The {1,2} family and its restriction to a prefix.
        for d in range(4, 10):
            points = [set(p) for p in combinations(range(d), 2)]
            table = [[2 - len(S & T) for S in points] for T in points]
            self.assertLessEqual(determinant_rank(table), d)
            self.assertLessEqual(determinant_rank([x[:-2] for x in table[:-2]]), d)


if __name__ == "__main__":
    unittest.main()
