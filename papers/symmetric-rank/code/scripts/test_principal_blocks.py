"""Small exact checks of the symmetric rank calculations and the block argument."""

from collections import Counter
from itertools import combinations, combinations_with_replacement, permutations, product
from math import prod
import unittest

from principal_blocks import independent_rows, minimum_block, principal


def matrices(n, signs=False, fixed=False):
    entries = (-1, 1) if signs else (0, 1)
    coords = list((combinations if fixed else combinations_with_replacement)(range(n), 2))
    for values in product(entries, repeat=len(coords)):
        a = [[int(fixed and signs and i == j) for i in range(n)] for j in range(n)]
        for (i, j), x in zip(coords, values):
            a[i][j] = a[j][i] = x
        yield tuple(map(tuple, a))


def det(a):
    """Leibniz formula, independent of the row operations under test."""
    total = 0
    for p in permutations(range(len(a))):
        inversions = sum(x > y for x, y in combinations(p, 2))
        total += (-1)**inversions * prod(a[i][j] for i, j in enumerate(p))
    return total


def direct_rank(a):
    for r in range(len(a), -1, -1):
        if any(det(principal(a, idx)) for idx in combinations(range(len(a)), r)):
            return r


def adjugate(a):
    idx = range(len(a))
    return tuple(tuple(
        (-1)**(i+j) * det([[a[k][l] for l in idx if l != i] for k in idx if k != j])
        for j in idx) for i in idx)


def transpose(a):
    return tuple(zip(*a, strict=True))


def mul(a, b):
    columns = transpose(b)
    return tuple(tuple(sum(x*y for x, y in zip(row, col, strict=True))
                       for col in columns) for row in a)


def congruence(a, s):
    return mul(transpose(s), mul(a, s))


def coordinate_changes(n, d):
    # Identity positions first. A column of the lower-left block is zero
    # or one signed unit. Different columns may use the same unit.
    choices = [(0,) * (n-d)] + [
        tuple(sign * (i == j) for i in range(n-d))
        for sign in (-1, 1) for j in range(n-d)
    ]
    for columns in product(choices, repeat=d):
        yield tuple(tuple(
            columns[j][i-d] if i >= d and j < d else int(i == j)
            for j in range(n)) for i in range(n))


def rank(a):
    return len(independent_rows(a))


class Blocks(unittest.TestCase):
    def test_minima(self):
        for n in range(1, 5):
            for a in matrices(n):
                r = direct_rank(a)
                self.assertEqual(rank(a), r)
                block = minimum_block(a)
                expected = min(direct_rank(principal(a, s))
                               for s in combinations(range(n), n - r//2))
                self.assertEqual(block.rank, expected)
                self.assertEqual(len(block.indices), n-r//2)
                self.assertTrue(set(block.pivot) <= set(block.indices))
                self.assertNotEqual(det(principal(a, block.pivot)), 0)
                self.assertEqual(direct_rank(principal(a, block.indices)), expected)

    def test_validity(self):
        for invalid in [(), ((1, 2),), ((1, 0), (1, 1)), ((2,),), ((1.0,),)]:
            with self.assertRaises(ValueError):
                minimum_block(invalid)
        with self.assertRaises(ValueError):
            minimum_block(((1,),), 0)
        with self.assertRaises(ValueError):
            minimum_block(((0,),), 2)
        self.assertEqual(minimum_block(((0, 0), (0, 0)), t=2).indices, (0,))

    def test_tripartite(self):
        a = tuple(tuple(int(i//2 != j//2) for i in range(6)) for j in range(6))
        self.assertEqual(rank(a), 3)
        self.assertEqual(minimum_block(a).rank, 3)

    def test_opening_examples(self):
        for t, first, second in [(60, 1770, 2535), (90, 4005, 3465)]:
            edges = tuple(combinations(range(100), 2))
            self.assertEqual(sum(j < t for i, j in edges), first)
            self.assertEqual(sum(i < t//2 for i, j in edges), second)

    def test_hollow_rank_two(self):
        for n in range(2, 7):
            count = rooted = 0
            for a in matrices(n, fixed=True):
                if rank(a) == 2:
                    count += 1
                    rooted += a[0][1]
            self.assertEqual(count, (3**n - 2**(n+1) + 1)//2)
            self.assertEqual(rooted, 3**(n-2))

    def test_sign_identities(self):
        for n in range(1, 6):
            for fixed in (False, True):
                small = Counter(rank(a) for a in matrices(n-1, fixed=fixed))
                large = Counter(rank(a) for a in matrices(n, signs=True, fixed=fixed))
                self.assertEqual(large, {r+1: 2**(n-fixed) * count for r, count in small.items()})

    def test_triangular_change(self):
        # V is scaled by det(U). Both adjugates use the same scaling,
        # since the change of basis has determinant one.
        cases = 0
        for n in range(2, 4):
            for u in matrices(n):
                if not det(u):
                    continue
                v = adjugate(u)
                for d in range(1, n):
                    i, h = range(d), range(d, n)
                    for s in coordinate_changes(n, d):
                        cases += 1
                        us = congruence(u, s)
                        vs = adjugate(us)
                        self.assertEqual(det(us), det(u))
                        self.assertEqual(mul(mul(s, vs), transpose(s)), v)
                        self.assertEqual(rank(principal(vs, h)), n-2*d + rank(principal(us, i)))
                        self.assertLessEqual(
                            d - rank([row[:d] for row in vs[d:]]), rank(principal(us, i)),
                        )
                        images = set()
                        for x in product((0, 1), repeat=n):
                            image, = mul((x,), s)
                            self.assertEqual(image[d:], x[d:])
                            for a in image[:d]:
                                self.assertTrue(-1 <= a <= 2)
                            images.add(image)
                        self.assertEqual(len(images), 2**n)
        self.assertGreater(cases, 0)

    def test_both_self_products(self):
        # On symmetric matrices of order 3, prescribing both restrictions
        # costs their triangular dimensions minus the overlap's dimension.
        def forms(basis):
            return tuple(
                tuple(x[i]*y[j] + (i != j) * x[j]*y[i]
                      for i, j in combinations_with_replacement(range(3), 2))
                for x, y in combinations_with_replacement(basis, 2)
            )

        vectors = [x for x in product((-1, 0, 1), repeat=3) if any(x) and x > (0, 0, 0)]
        bases = [(x,) for x in vectors] + [p for p in combinations(vectors, 2) if rank(p) == 2]
        restrictions = {a: forms(a) for a in bases}
        for a, b in product(bases, repeat=2):
            overlap = len(a) + len(b) - rank(a+b)
            expected = len(restrictions[a]) + len(restrictions[b]) - overlap*(overlap+1)//2
            self.assertEqual(rank(restrictions[a] + restrictions[b]), expected)

    def test_corner_count(self):
        # Test the two-cube estimate used twice in the proof. Both maps
        # have invertible linear parts. The target is a translated binary square.
        words = tuple(product((0, 1), repeat=2))
        maps = [mul(words, m) for m in product(words, repeat=2) if det(m)]
        for p, q in product(maps, repeat=2):
            totals = Counter((x+u, y+v) for (x, y), (u, v) in product(p, q))
            self.assertLessEqual(sum(a*a for a in totals.values()), 6**2)
            for i, j in product(range(-1, 5), repeat=2):
                hits = sum(totals[i+a, j+b] for a, b in words)
                self.assertLessEqual(hits * 4, 3 * 16)


if __name__ == "__main__":
    unittest.main()
