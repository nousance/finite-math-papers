"""Small independent counts for the fair-sign expansion. No third-party packages."""

from fractions import Fraction
from itertools import combinations
import unittest

from corank_two import (
    BOUNDARY,
    classes,
    coefficient_tables,
    evaluate,
    mass,
    rank,
    shadow,
    sign_span,
    sign_words,
    six_without_copy,
)


def directions_up_to_sign(n):
    """Represent the antipodal pairs of sign vectors exactly once."""
    return [(1, *tail) for tail in sign_words(n - 1)]


def hyperplane_count():
    # A closed rank-four section of the five-cube with mass 1/4
    # has eight vertices, hence exactly four projective basis points.
    directions = directions_up_to_sign(5)
    total = 0
    for basis in combinations(directions, 4):
        if rank(basis) != 4:
            continue
        if not any(p not in basis and rank([*basis, p]) == 4 for p in directions):
            total += 1
    return total


def small_law(n):
    # Orient the first row and column positively. Every such array has the
    # same number of preimages. The normalized interior is still uniform.
    tail = point = 0
    for interior in sign_words((n - 1)**2):
        rows = [(1,) * n]
        rows.extend((1, *interior[i:i+n-1]) for i in range(0, len(interior), n-1))
        defect = n - rank(rows)
        tail += defect >= 2
        point += defect == 2
    return Fraction(tail, 2**len(interior)), Fraction(point, 2**len(interior))


class Counts(unittest.TestCase):
    def test_rank(self):
        self.assertEqual(rank([]), 0)
        self.assertEqual(rank([(0, 1), (0, -2), (1, 0)]), 2)
        self.assertEqual(rank([(2, 1, 1), (1, 2, 1), (3, 3, 2)]), 2)

    def test_class_cutoff(self):
        self.assertEqual(len(list(classes())), 12)
        for parts, p, _ in classes():
            accepted = list(sign_span(parts))
            self.assertEqual(Fraction(len(accepted), 2**sum(parts)), p)
            self.assertEqual(rank(accepted), sum(parts)-2)
        self.assertEqual(mass((2, 2, 4)), BOUNDARY)
        self.assertLess(mass((2, 4, 4)), BOUNDARY)
        self.assertEqual(mass((1, 2, 3)), 0)

    def test_exceptional_planes(self):
        self.assertEqual(hyperplane_count(), 80)
        self.assertEqual(six_without_copy(), 1440)

    def test_intersection(self):
        for parts, r in [((4,), 7), ((3, 2), 10), ((2, 2, 2), 13)]:
            self.assertEqual(shadow(parts), r)

    def test_finite_sum(self):
        tail, point = coefficient_tables()
        self.assertEqual(
            evaluate(12, tail), Fraction(344304179556889392328565, 77371252455336267181195264),
        )
        self.assertEqual(
            evaluate(12, point), Fraction(343902908830090681134965, 77371252455336267181195264),
        )
        with self.assertRaises(ValueError):
            evaluate(1, tail)

    def test_omitted_error_at_small_sizes(self):
        self.assertEqual(small_law(2), (0, 0))
        self.assertEqual(small_law(3), (Fraction(1, 16), Fraction(1, 16)))
        self.assertEqual(small_law(4), (Fraction(25, 256), Fraction(49, 512)))
        for n in (3, 4):
            for table, value in zip(coefficient_tables(), small_law(n)):
                self.assertEqual(evaluate(n, table), 2 * value)


if __name__ == "__main__":
    unittest.main()
