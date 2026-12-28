"""Reproduce the coefficient checks for fair signs and biased bits.

Use Python 3 with the standard library. Polynomials in (t,c) or (t,y) use
integer coefficients over a shared positive denominator. One-variable
checks use the second variable. All interval endpoints are in thousandths.
"""

from collections import defaultdict
from fractions import Fraction
from math import comb, gcd, lcm


class Polynomial:
    def __init__(self, terms, denominator=1):
        if isinstance(terms, int):
            terms = {(0, 0): terms}
        if denominator <= 0:
            raise ValueError("denominator must be positive")
        factor = gcd(denominator, *terms.values())
        self.terms = {key: v // factor for key, v in terms.items() if v}
        self.denominator = denominator // factor

    def __mul__(self, other):
        if isinstance(other, int):
            other = Polynomial(other)
        terms = defaultdict(int)
        for (i, j), x in self.terms.items():
            for (k, l), y in other.terms.items():
                terms[i + k, j + l] += x * y
        return Polynomial(terms, self.denominator * other.denominator)

    __rmul__ = __mul__

    def __add__(self, other):
        if isinstance(other, int):
            other = Polynomial(other)
        denominator = lcm(self.denominator, other.denominator)
        terms = defaultdict(int)
        for part in (self, other):
            scale = denominator // part.denominator
            for key, value in part.terms.items():
                terms[key] += scale * value
        return Polynomial(terms, denominator)

    __radd__ = __add__

    def __sub__(self, other):
        return self + (-1) * other

    def __rsub__(self, other):
        return other + (-1) * self

    def __truediv__(self, divisor):
        return Polynomial(self.terms, self.denominator * divisor)

    def __pow__(self, exponent):
        if exponent <= 1:
            return self if exponent else Polynomial(1)
        half = self ** (exponent // 2)
        square = half * half
        return square * self if exponent % 2 else square

    def dt(self):
        return Polynomial({
            (i - 1, j): i * v for (i, j), v in self.terms.items() if i
        }, self.denominator)

    def divide_monomial(self, k, l):
        """Divide by t^k y^l, requiring exact cancellation."""
        if any(i < k or j < l for i, j in self.terms):
            raise ValueError(f"missing factor t^{k} y^{l}")
        return Polynomial({
            (i - k, j - l): v for (i, j), v in self.terms.items()
        }, self.denominator)


def transform(coefficients, a, b, scale):
    """Return coefficients of (scale*(1+x))^d f((a+b*x)/(scale*(1+x)))."""
    result = []
    power = 1
    for k, v in enumerate(reversed(coefficients)):
        result = [
            (a * result[i] if i < k else 0)
            + (b * result[i-1] if i else 0)
            + v * power * comb(k, i)
            for i in range(k + 1)
        ]
        power *= scale
    return result


def transformed(poly, a=0, b=1000):
    """Expand on [0,1] times [a/1000,b/1000] by the Appendix B recurrence."""
    d, e = (max(axis) for axis in zip(*poly.terms))
    rows = [
        transform([poly.terms.get((i, j), 0) for i in range(d + 1)], 0, 1, 1)
        for j in range(e + 1)
    ]
    terms = {
        (i, j): v
        for i, column in enumerate(zip(*rows))
        for j, v in enumerate(transform(column, a, b, 1000))
    }
    return Polynomial(terms, poly.denominator * 1000**e)


def check(name, poly, expected, minimum_row=None):
    d, e = (max(axis) for axis in zip(*poly.terms))
    zeros = (d + 1) * (e + 1) - len(poly.terms)
    if min(poly.terms.values()) < 0:
        raise ValueError(f"{name} has a negative coefficient")
    if (d, e, zeros) != expected:
        raise ValueError(f"{name} has unexpected degrees or zero count")
    if d == 0 and any((0, j) in poly.terms for j in range(zeros)):
        raise ValueError(f"{name} has a zero outside the initial coefficients")
    if minimum_row is not None:
        for i in range(d + 1):
            row = [poly.terms[i, j] for j in range(e + 1)]
            if row[0] != min(row) or (
                row[0] * minimum_row.denominator
                != minimum_row.terms[i, 0] * poly.denominator
            ):
                raise ValueError(f"{name} has a different minimum at degree {i}")
    least = Fraction(min(poly.terms.values()), poly.denominator)
    print(
        f"{name:15}  degrees {d:2d}, {e:2d}   positive {len(poly.terms):3d}"
        f"   zeros {zeros:2d}   least positive {least}"
    )


def scalar_check(t, c, m, H, N, K, R):
    """Compute H^8 Q in Appendix B with b=N/H, lambda=K/H.

    R, U, L, G below are H times the corresponding polynomials in the
    paper. T is H^4 times its counterpart. H is independent of t.
    """
    s = 1+c
    U = H + c*((1-2*t)*R + 2*t*(1-t)*R.dt())
    L = H - K*t
    G = 2*s**2*H - N*t
    T = t*(1-t)*(G*R + 2*s*H**2)**2
    # Clear 2(s+1) L G^3 from D' and combine with the U' term.
    numerator = (
        2*(s+1)*H**3*L*G**3*U.dt()
        + m*U*N*((s+1)*H**3*G**2*(G-2*L) - c*L*(G*T.dt()+2*N*T))
    )
    return numerator.divide_monomial(1, 0)


def verify():
    t, c = Polynomial({(1, 0): 1}), Polynomial({(0, 1): 1})
    m = 1 + 3*c*(13+3*c)/8
    R = 1 + 2*t/3 + t**2/2 + (5-31*c)*t**3/10 + (23*c-9)*t**4/10
    Q = scalar_check(t, c, m, 1, 1, Polynomial(10)/13, R)
    x = Polynomial({(1, 0): 1})
    base = transformed(Q) * (1+x**2)
    fixed = base * (1+16*x**2+16*x**6+x**8)
    slope = base * x**4
    # At A=16 two affine tests give 112 <= B <= 144 for integer B.
    for i, valid, invalid in [(20, 112, 111), (19, 144, 145)]:
        at_edge = (fixed + valid*slope).terms.get((i, 13), 0)
        beyond = (fixed + invalid*slope).terms.get((i, 13), 0)
        if not at_edge >= 0 > beyond:
            raise ValueError("unexpected multiplier interval")
    W = (1+x**2) * (1+16*x**2+128*x**4+16*x**6+x**8)
    check("W Q", fixed + 128*slope, (27, 13, 0), 14*(2+x)**2*(1+x)**15*W/13)


def verify_biased_ranges():
    """Section 10. The crossing and fourth moment bounds."""
    delta = Polynomial({(0, 1): 1})
    w = 1-delta
    a = w**2 + delta**2
    check("single vs pair", transformed(a**2*(1-2*delta)-w**6, 0, 440), (0, 6, 2))
    L = (398 + 252*(1-4*delta*w))/1000
    check("fourth moment", transformed(w*L**2-(L+delta*w**4)**3, 250, 500), (0, 15, 0))

    # q^2(1-q) decreases and q+(1-q)^2/(2q) increases here.
    for bias, lower, upper in [(445, 9076, 9077), (446, 9080, 9081)]:
        delta = Fraction(bias, 1000)
        w = 1-delta
        lo, hi = Fraction(lower, 10000), Fraction(upper, 10000)
        if not hi**2*(1-hi) < delta*w**3 < lo**2*(1-lo):
            raise ValueError(f"wrong bracket for q_L at delta={delta}")
        ratio = (w**2+delta**2)/w
        if bias == 445 and not ratio < lo+(1-lo)**2/(2*lo):
            raise ValueError("wrong sign at the lower crossing endpoint")
        if bias == 446 and not ratio > hi+(1-hi)**2/(2*hi):
            raise ValueError("wrong sign at the upper crossing endpoint")
    lo, hi = Fraction(7195, 100000), Fraction(7196, 100000)
    if not 2*lo*(1-2*lo)**2 < Fraction(27, 256) < 2*hi*(1-2*hi)**2:
        raise ValueError("wrong bracket for p_L at delta=1/4")
    print("Biased crossing brackets verified")


def verify_biased_displacement():
    """Appendix B.1. Use b=lambda=r at the lower endpoint."""
    t, y = Polynomial({(1, 0): 1}), Polynomial({(0, 1): 1})
    c = y**2
    m = Polynomial(3)/2 + 3*c
    H, N = 1+3*y, 4*y
    R = H + 2*H*t/3 + N*t**2/2
    Q = scalar_check(t, c, m, H, N, N, R)
    x = Polynomial({(1, 0): 1})
    P = transformed(Q.divide_monomial(0, 2), 0, 500)
    check("H^8 Q/y^2", P, (11, 24, 0), 64*(1+x)**11/3)


if __name__ == "__main__":
    verify()
    verify_biased_ranges()
    verify_biased_displacement()
