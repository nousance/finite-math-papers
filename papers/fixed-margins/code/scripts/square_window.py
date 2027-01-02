"""Rational enclosures for the density and degree constants in regular-squares.

This only evaluates the sufficient conditions. It gives no finite-size
guarantee on the probability and does not locate a probability transition.
"""

from fractions import Fraction as Q
from math import ceil, floor, isqrt


def log_bounds(x, terms=48):
    """Enclose log(x) by the odd-power series with a geometric tail."""
    x = Q(x)
    if x <= 0 or terms < 1:
        raise ValueError("expected a positive argument and a positive term count")
    if x < 1:
        low, high = log_bounds(Q(1) / x, terms)
        return -high, -low
    z = (x - 1) / (x + Q(1))
    power = z
    total = Q(0)
    for j in range(terms):
        total += 2 * power / (2 * j + 1)
        power *= z * z
    return total, total + 2 * power / ((2 * terms + 1) * (1 - z * z))


def surplus_bounds(p):
    """Return lower and upper bounds for 3 p (1-p) log(3) - H(p)."""
    p = Q(p)
    return tuple(
        3 * p * (1 - p) * a + p * b + (1 - p) * c
        for a, b, c in zip(log_bounds(3), log_bounds(p), log_bounds(1 - p))
    )


def endpoint_bounds():
    """Return rational brackets for p_* and the open coefficient limit in A.1."""
    a, b = Q(15432977607, 10**11), Q(15432977608, 10**11)
    if not surplus_bounds(a)[1] < 0 < surplus_bounds(b)[0]:
        raise ArithmeticError("the density bracket does not straddle zero")

    # Enclose the two terms of the derivative separately on [a, b].
    log3_lo, log3_hi = log_bounds(3)
    slope_lo = 3 * (1 - 2*b) * log3_lo - log_bounds((1 - a) / a)[1]
    slope_hi = 3 * (1 - 2*a) * log3_hi - log_bounds((1 - b) / b)[0]
    if not 0 < slope_lo <= slope_hi:
        raise ArithmeticError("positive slope required")
    scale = 10**14
    root = isqrt(2 * scale**2)
    low = 2 * Q(root, scale) * a * (1 - a) * log3_lo / slope_hi
    high = 2 * Q(root + 1, scale) * b * (1 - b) * log3_hi / slope_lo
    return (a, b), (low, high)


def rounded(bounds, digits):
    """Display outward-rounded decimal endpoints strictly enclosing the value."""
    scale = 10**digits
    lower, upper = bounds
    lo, hi = ceil(lower * scale) - 1, floor(upper * scale) + 1
    if not 0 <= lo <= hi < scale:
        raise ArithmeticError("this display expects endpoints inside (0, 1)")
    return f"0.{lo:0{digits}d}", f"0.{hi:0{digits}d}"


if __name__ == "__main__":
    density, coefficient = endpoint_bounds()
    for label, interval in (("p_*", density), ("C_*", coefficient)):
        a, b = rounded(interval, 9)
        print(f"{a} < {label} < {b}")
