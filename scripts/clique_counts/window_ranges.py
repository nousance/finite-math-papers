"""Exact certificates for the stronger finite ranges in Appendix C.

Run with standard Python and assertions enabled. The list contains only
positive witnesses. No optimality or completeness of the search is needed.
"""

from __future__ import annotations

import json
from functools import lru_cache
from pathlib import Path

from order_ranges import Plan, fitted
from order_windows import cap, check

# (first n, numerator, denominator)
RATES = (
    (10, 2, 3), (216, 7, 10), (357, 3, 4), (468, 4, 5),
    (1253, 9, 10), (3210, 19, 20), (9791, 49, 50),
    (22153, 99, 100), (50809, 199, 200),
)
EXPONENTS = {
    512: 412, 1024: 909, 1153: 1036, 2048: 1907,
    4096: 3926, 8192: 8008, 16384: 16182, 65536: 65292,
}
TOP = 1 << 17


def bound(n):
    """Largest exponent z covered at n, with the table only at individual n."""
    rate = max((num * n // den for start, num, den in RATES if n >= start), default=n // 2)
    return max(rate, EXPONENTS.get(n, 0) - 1)


def certificate(plan, n, z):
    width = z - 2 - plan.b
    return (
        plan.top <= z - 2 and plan.U <= 1 << (z - 2)
        and z + plan.X + 5 + cap(width) <= n <= z - 2 + plan.X + (1 << (width + 1))
    )


def large_plan(n, z):
    """Dyadic schedule for n > 2^17 and n/2 < z <= 199n/200."""
    N = (n - 1).bit_length()
    g = (N - 1).bit_length()
    m = z - 2 - (N + 4 * g + 40)
    a0 = 10 * g + 14
    left = m - a0
    q = 1 << ((left // 5).bit_length() - 1)
    blocks = []
    while q >= 1 << (g + 1):
        t = left // q - 4
        blocks.append((q.bit_length() - 1, t, g))
        left -= t * q
        q //= 2
    return Plan(a0, blocks)


@lru_cache(maxsize=1)
def rows():
    return json.loads(Path(__file__).with_suffix(".json").read_text())


def plan_for(n, z):
    if n > TOP and n < 2 * z:
        return large_plan(n, z)
    for lo, hi, blocks in rows():
        if lo <= z <= hi and blocks:
            return fitted(blocks)
    return None


def targets():
    """Group every required pair by z, keeping the least n and the larger bound 2z-1."""
    # For the rates alone, floor(rate*n) is nondecreasing. The extra
    # table bounds may apply at isolated n, so take their minimum separately.
    n = RATES[0][0]
    for z in range(n // 2 + 1, bound(TOP) + 1):
        while max(num * n // den for start, num, den in RATES if n >= start) < z:
            n += 1
        least = min([n] + [m for m, e in EXPONENTS.items() if m < 2 * z and z < e])
        yield z, least, min(2 * z - 1, TOP)


def verify():
    if not __debug__:
        raise RuntimeError("use Python with assertions enabled")
    check()
    table = iter(rows())
    end = 0
    count = 0
    for z, first, last in targets():
        if z > end:
            start, end, blocks = next(table)
            assert start == z <= end
            plan = fitted(blocks) if blocks else None
            assert not blocks or all(t <= 5 for _, t, _ in blocks)
        assert first <= last <= TOP
        if plan is None:
            assert z + cap(z) <= first
        else:
            assert certificate(plan, first, z) and certificate(plan, last, z)
        count += last - first + 1
    assert end == bound(TOP) and next(table, None) is None
    print(f"{len(rows())} intervals through z={end} cover {count} pairs, including the table")
    for n, e in EXPONENTS.items():
        print(f"{n:6} points: every integer y with {n} < y < 2^{e}")


if __name__ == "__main__":
    verify()
