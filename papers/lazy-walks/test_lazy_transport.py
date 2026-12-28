"""Independent checks of the two substitutions used in Appendix B."""

from contextlib import redirect_stdout
from fractions import Fraction
from io import StringIO
from itertools import product
from unittest import TestCase

from check_lazy_transport import (
    Polynomial, check, transformed, verify, verify_biased_displacement,
    verify_biased_ranges,
)


def evaluate(poly, x, y):
    return sum(
        Fraction(coefficient, poly.denominator) * x**i * y**j
        for (i, j), coefficient in poly.terms.items()
    )


class Displacement(TestCase):
    def test_change_of_box(self):
        poly = Polynomial({(0, 0): -2, (3, 2): 17, (1, 4): -11, (2, 1): 1}, 13)
        for low, high in [(0, 1000), (0, 500), (0, 440), (250, 500)]:
            result = transformed(poly, low, high)
            for x, y in product(range(4), range(5)):
                t = Fraction(x, 1 + x)
                v = Fraction(low + high * y, 1000 * (1 + y))
                self.assertEqual(
                    evaluate(result, x, y),
                    (1 + x)**3 * (1 + y)**4 * evaluate(poly, t, v),
                )

    def test_failed_sign_or_minimum(self):
        for poly in [
            {(0, 0): 1, (0, 1): -1},
            {(0, 0): 2, (0, 1): 1},
            {(0, 0): 2, (0, 1): 3},
            {(0, 0): 1, (0, 2): 1},
        ]:
            with self.assertRaises(ValueError):
                check("test", Polynomial(poly), (0, 1, 0), Polynomial(1))

    def test_two_rectangles(self):
        output = StringIO()
        with redirect_stdout(output):
            verify()
            verify_biased_ranges()
            verify_biased_displacement()
        lines = [" ".join(line.split()) for line in output.getvalue().splitlines()]
        self.assertIn("W Q degrees 27, 13 positive 392 zeros 0 least positive 14/13", lines)
        self.assertIn("H^8 Q/y^2 degrees 11, 24 positive 300 zeros 0 least positive 64/3", lines)
