"""Finite check in the proof of Theorem F of Paper 5, and its other numerical steps.

Run with python3 near_equality.py. All comparisons are exact.
"""

from fractions import Fraction as Q
from math import isqrt

STARTS = 32, 34, 35, 36, 37, 39


def bound(s, z):
    """The integer G_s(z). It bounds 2^s beta e when the largest count is z."""
    room = Q(s, 3) + Q(1, 25) - z
    caps = (min(z, room / (1 - Q(1, 2**(j - 1))) // 1) for j in range(2, s - 5))
    return (2 * s - z) * (2**z + sum(2**m for m in caps))


def finite_check():
    for s in STARTS:
        values = [bound(s, z) for z in range(s // 3 + 1)]
        best = max(values)
        assert values.index(best) == s // 3 and best**2 < 2**s
        print(f"s={s}: largest G {best} at z={s // 3}, below {isqrt(2**s)}")
    for s in {32} | set(range(34, 200)):
        assert all(bound(s, z)**2 < 2**s for z in range(s // 3 + 1))
    assert 4 * Q(31, 25) * Q(6, 5) < 8


def exception():
    """At s=33 no admissible split graph can hold the table of size 2^32+2^11 by 55."""
    rows, columns, rank = 2**32 + 2**11, 55, 34
    product = Q(rows * columns, 2**(rank - 1))
    assert columns > 34 and product >= Q(5, 6) * 33 * (1 + Q(1, 2**32))
    count = 0
    for q in range(1, 34):
        for t in range(q):
            # q - t/2 < P - 2^(-33/2), compared by squaring
            gap = product - q + Q(t, 2)
            if gap > 0 and gap**2 * 2**33 > 1:
                continue
            count += 1
            n = rank - q
            assert 2**(q - 1) + n * 2**t < rows and q * 2**n < rows
    print(f"s=33: {count} pairs (q,t) satisfy the estimate, none has enough rows")


def below(value, power, bits):
    """value * 2^(power) < 1 for rational power with denominator dividing bits."""
    e = power * bits
    assert e.denominator == 1
    return Q(value)**bits * Q(2)**int(e) < 1


def estimates(last=400):
    for s in range(32, last + 1):
        t = Q(3 * s, 4) - 2
        eta = Q(1, 24 * s)
        assert 3 * (s - 3) < 4 * t and t - Q(1, 4) > Q(5 * (s + 2), 8)
        # Exceptional rows. Split each target between the two terms.
        assert below(24 * s / Q(13, 20), Q(11 - s, 2), 2)
        assert below(24 * s * 2 * s / Q(7, 20), 4 - Q(2 * s, 3), 3)
        assert below(100 / Q(7, 10), Q(17 - s, 2), 2)
        assert below(100 * 2 * s / Q(3, 10), Q(17 - 2 * s, 3), 3)
        assert below(64 * s * 2 * s, s + 4 - 2 * t / Q(19, 25), 38)
        assert below(64 * s / Q(11, 20), Q(41, 10) - Q(s, 2), 10)
        assert below(64 * s * 2 * s / Q(9, 20), Q(31, 10) - Q(2 * s, 3), 30)
        assert (s + 2) * eta < Q(1, 20) and Q(s + 2, 64 * s) < Q(1, 50)
        # Descent and the last table.
        assert t - 1 > Q(s, 2) and below((s + 2)**2 * t * Q(25, 8)**2, 4 - t, 4)
        assert t / (s + 3) > Q(5, 8) and (t - Q(2, 25)) / (s - 5) > Q(3, 4)
        assert below((t - 1) * (Q(s, 4) - 1) * Q(25, 2), -t / 2, 8)
        # Ordinary rows.
        assert Q(s + 2, 2) < t - Q(1, 4)
        assert 16 * t / 9 > s + 7
        assert 256 * t / 129 > s + 1 + Q(12 * s, 25) - 5
        assert below((s + 2) * Q(100, 3), 5 - Q(12 * s, 25), 25)
        assert 3 * eta * (s + 2) < Q(3, 20)
        assert 2 * t - Q(1, 2) - (s + 2) > 5
        assert (Q(9, 8) + 7 * eta) * Q(s + 2, 2) < t
        # Ordinary columns.
        assert (Q(1, 2) + eta) * (s + 6) < t
        assert eta * (s + 3) < Q(1, 20) and (t - Q(1, 20)) / (s + 3) > Q(5, 8)
    print(f"estimates of B.7 and B.8: s=32 through {last}")


if __name__ == "__main__":
    finite_check()
    exception()
    estimates()
