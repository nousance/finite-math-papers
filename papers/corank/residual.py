"""Enclose the conditional type frequencies in Paper 1, Appendix C.

With just r and m, find the first n >= m at which H(m,n) exceeds J(m,n).
With n as well, report the conditional frequencies of the two specified
row counts and the two column counts. The hypothesis on m is enforced.
"""

from __future__ import annotations

import argparse
from decimal import (
    Context, Decimal, DecimalException, MAX_EMAX, MIN_EMIN,
    ROUND_CEILING, ROUND_FLOOR, Underflow,
)


def _context(rounding, prec=80):
    ctx = Context(prec=prec, rounding=rounding, Emin=MIN_EMIN, Emax=MAX_EMAX)
    ctx.traps[Underflow] = True
    return ctx


_DOWN, _UP = _context(ROUND_FLOOR), _context(ROUND_CEILING)
_ONE = Decimal(1)


def _power(ctx, base, n):
    # Only nonnegative products and sums in the prescribed rounding direction.
    answer = _ONE
    while n:
        if n & 1:
            answer = ctx.multiply(answer, base)
        n >>= 1
        if n:
            base = ctx.multiply(base, base)
    return answer


def _difference(ctx, base, n):
    """(b+1)^n - b^n via the off-diagonal of [[b+1,1],[0,b]]^n."""
    a = ctx.add(base, 1)
    big, small, gap = _ONE, _ONE, Decimal(0)
    for digit in bin(n)[2:]:
        gap = ctx.multiply(gap, ctx.add(big, small))
        big, small = ctx.multiply(big, big), ctx.multiply(small, small)
        if digit == "1":
            gap = ctx.add(ctx.multiply(gap, a), small)
            big, small = ctx.multiply(big, a), ctx.multiply(small, base)
    return gap


def minimum(r):
    if r < 16:
        raise ValueError("rank must be at least 16")
    return 512 * r * r * (2 * r - 1).bit_length()


def _weights(ctx, r, x, y):
    """Bound 2^r (r-1)! times J and H using the same rounding for each."""
    h = r - 1
    b = _power(ctx, 2, r - 2)
    slots = ctx.multiply(_power(ctx, 2 * h, x), _difference(ctx, b, y))
    fours = ctx.multiply(_power(ctx, r + 1, x), _power(ctx, ctx.multiply(b, Decimal("1.5")), y))
    fours = ctx.divide(ctx.multiply(fours, h * (h - 1)), 6)
    # For j <= 2h, j! S(x,j) lies between (1-10^-100) j^x and j^x.
    # The missing fraction is at most j exp(-x/j), since x >= minimum(r).
    if ctx.rounding == ROUND_FLOOR:
        occupancy = ctx.subtract(1, Decimal("1e-100"))
        return ctx.multiply(slots, occupancy), ctx.multiply(fours, occupancy)
    return slots, fours


def shares(r: int, m: int, n: int) -> dict[str, tuple[Decimal, Decimal]]:
    """Conditional on rank r and more than r types in both directions."""
    if n < m or m < minimum(r):
        raise ValueError("need n >= m >= 512 r^2 ceil(log2(2r))")
    lo = _weights(_DOWN, r, m, n) + _weights(_DOWN, r, n, m)
    hi = _weights(_UP, r, m, n) + _weights(_UP, r, n, m)
    low_total = high_total = Decimal(0)
    for a, b in zip(lo, hi, strict=True):
        low_total = _DOWN.add(low_total, a)
        high_total = _UP.add(high_total, b)
    # Both absolute count errors are <= delta R, delta = exp(-m/(32r)).
    # Thus 2 delta / (1-delta) <= 10^-100 throughout this range.
    err = Decimal("1e-100")
    names = [f"{2 * r - 2} rows", f"{r + 1} rows", f"{2 * r - 2} columns", f"{r + 1} columns"]
    return {
        name: (
            max(Decimal(0), _DOWN.subtract(_DOWN.divide(a, high_total), err)),
            min(_ONE, _UP.add(_UP.divide(b, low_total), err)),
        )
        for name, a, b in zip(names, lo, hi, strict=True)
    }


def first_width(r: int, m: int) -> int:
    """First n >= m with H(m,n) > J(m,n). Only decide strict comparisons."""
    if m < minimum(r):
        raise ValueError("m below the cutoff")

    def larger(n):
        j_lo, h_lo = _weights(_DOWN, r, m, n)
        j_hi, h_hi = _weights(_UP, r, m, n)
        if h_lo > j_hi:
            return True
        if h_hi < j_lo:
            return False
        raise ArithmeticError(f"weights too close at width {n} for the current precision")

    lo, hi = m - 1, m
    while not larger(hi):
        lo, hi = hi, 2 * hi
    while hi > lo + 1:
        mid = (lo + hi) // 2
        if larger(mid):
            hi = mid
        else:
            lo = mid
    return hi


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for arg in ("r", "m"):
        parser.add_argument(arg, type=int)
    parser.add_argument("n", nargs="?", type=int)
    args = parser.parse_args()
    try:
        if args.n is None:
            print("first n with H(m,n) > J(m,n)", first_width(args.r, args.m))
            return
        values = shares(args.r, args.m, args.n)
        down, up = _context(ROUND_FLOOR, 12), _context(ROUND_CEILING, 12)
        for name, (lo, hi) in values.items():
            print(name, down.plus(lo), "to", up.plus(hi))
    except DecimalException:
        parser.error("number outside the available decimal range")
    except (ValueError, ArithmeticError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
