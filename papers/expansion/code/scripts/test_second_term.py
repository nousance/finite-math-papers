"""Independent finite counts for the square and span lower bounds."""

from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import comb, factorial, prod
import unittest

from second_term import Law, corner, span, square


def samples(n, r, weights):
    letters = tuple(j-1 for j, w in enumerate(weights) if w)
    for seq in product(letters, repeat=n*r):
        rows = [seq[i:i+n] for i in range(0, n*r, n)]
        yield rows, prod(weights[x+1] for x in seq)


def counts(rows):
    a = b = 0
    for side in (rows, list(zip(*rows))):
        for x, y in combinations(side, 2):
            a += (x == y) + (x == tuple(-u for u in y))
        for w, x, y, z in combinations(side, 4):
            for i, j, k in product((-1, 1), repeat=3):
                b += all(v+i*p+j*q+k*r == 0 for v, p, q, r in zip(w, x, y, z))
    return a, b


def triple_counts(rows):
    existing = rows + [tuple(-u for u in v) for v in rows]
    hits = copies = 0
    for x, y, z in combinations(rows, 3):
        for i, j in product((-1, 1), repeat=2):
            v = tuple(a+i*b+j*c for a, b, c in zip(x, y, z))
            if all(abs(u) == 1 for u in v):
                hits += 1
                copies += existing.count(v)
    return hits, copies


class SecondTermTests(unittest.TestCase):
    def test_all_square_moments(self):
        for n, weights in [(2, (1, 3, 2)), (3, (2, 1, 4)), (4, (1, 0, 2))]:
            with self.subTest(n=n):
                actual = square(n, Law(*weights))
                sums = [0]*5
                for rows, w in samples(n, n, weights):
                    a, b = counts(rows)
                    for i, x in enumerate((a, b, comb(a, 2), a*b, comb(b, 2))):
                        sums[i] += w*x
                self.assertEqual(
                    [Fraction(x, sum(weights)**(n*n)) for x in sums],
                    [actual.pairs, actual.fours, actual.pair_pair,
                     actual.pair_four, actual.four_four],
                )

    def test_span_moments_and_sign_reversal(self):
        for n, r, weights in [(4, 3, (1, 1, 2)), (5, 4, (1, 0, 1))]:
            with self.subTest(n=n):
                actual = span(n, r, Law(*weights))
                # Collapse identical coordinates. Sort the n columns and
                # multiply by the multinomial count, independently of the script.
                cols = tuple(samples(1, r, weights))
                hits = pairs = copies = 0
                for ids in combinations_with_replacement(range(len(cols)), n):
                    w = factorial(n) // prod(factorial(j) for j in Counter(ids).values())
                    w *= prod(cols[i][1] for i in ids)
                    rows = [tuple(cols[i][0][j][0] for i in ids) for j in range(r)]
                    a, c = triple_counts(rows)
                    hits += w*a
                    pairs += w*comb(a, 2)
                    copies += w*c
                denom = sum(weights)**(n*r)
                self.assertEqual(
                    [Fraction(x, denom) for x in (hits, pairs, copies)],
                    [actual.triples, actual.triple_triple, actual.copies],
                )
                self.assertEqual(actual, span(n, r, Law(*reversed(weights))))

    def test_ternary_corner_by_columns_and_rows(self):
        law = Law(6, 1, 3)
        for s in [(1, 1), (1, -1), (1, -1, -1, 1)]:
            for t in [(1, -1, -1, -1), (1, 1, 1, 1)]:
                self.assertEqual(corner(s, t, law), corner(t, s, law))

    def test_fair_sign_coefficients(self):
        for n in (4, 5, 10, 24, 60, 100):
            a, b = square(n), span(n, n-1)
            self.assertEqual(a.pairs, 4*comb(n, 2)*Fraction(1, 2)**n)
            self.assertEqual(a.fours, 16*comb(n, 4)*Fraction(3, 8)**n)
            self.assertEqual(b.triples, 4*comb(n-1, 3)*Fraction(3, 4)**n)

    def test_bounds_and_small_size_caution(self):
        a = square(24)
        self.assertGreater(a.pair_free_singular_lower, a.fours*Fraction(9994, 10000))
        self.assertLess(a.pair_free_singular_lower, a.fours*Fraction(9995, 10000))
        self.assertGreater(span(24, 23).triples, 7)
        self.assertEqual(span(24, 23).extra_lower, 0)
        b = span(60, 59)
        self.assertGreater(b.extra_lower, b.triples*Fraction(9949, 10000))
        self.assertEqual(square(4).pair_free_singular_lower, 0)
        self.assertEqual(span(2, 1).extra_lower, 0)

    def test_input_and_extreme_laws(self):
        for invalid in [(1, -1, 2), (0, 0, 0), (1.0, 1, 1)]:
            with self.assertRaises(ValueError):
                Law(*invalid)
        with self.assertRaises(ValueError):
            square(0)
        with self.assertRaises(ValueError):
            span(5, 5)
        self.assertEqual(square(5, Law(0, 1, 0)).pair_free_singular_lower, 0)
        self.assertEqual(span(7, 6, Law(1, 0, 0)).extra_lower, 0)
        self.assertEqual(square(6, Law(2, 1, 4)), square(6, Law(6, 3, 12)))


if __name__ == "__main__":
    unittest.main()
