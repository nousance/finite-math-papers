"""Exact rank-six majority comparisons from a supplied binary count table.

The computation certifies the finite part of the rounding theorem. The
unbounded tail also uses the real-field estimate in Bugeaud, Mignotte and
Siksek, Theorem 9.4. No floating-point logarithms or external packages.
"""

from collections import Counter
from fractions import Fraction
from math import comb, factorial
from pathlib import Path
import sys


def terms(path):
    """Use both orders of every rectangular type pair."""
    pairs = {}
    for line in path.read_text().splitlines():
        d, i, j, count = map(int, line.split())
        assert (d, i, j) not in pairs and count > 0
        pairs[d, i, j] = count
    assert len(pairs) == 220
    assert all(pairs[d, j, i] == c for (d, i, j), c in pairs.items())
    margin = Counter()
    binary = Counter()
    for (d, i, j), count in pairs.items():
        if d != 5:
            continue
        a, b = i+1, j+1
        weight = Fraction(count, factorial(a)*factorial(b))
        sign = 1 if min(a, b) == 7 else -1
        for u in range(1, a+1):
            for v in range(1, b+1):
                c = weight * comb(a, u) * comb(b, v) * (-1)**(a+b-u-v)
                binary[u*v] += 2880 * c * u*v
                if min(a, b) >= 7:
                    margin[u*v, v] += 23040 * sign * c
    assert all(c.denominator == 1 for c in (*binary.values(), *margin.values()))
    assert sum(bool(c) for c in binary.values()) == 94
    return {k: int(c) for k, c in margin.items() if c}, {
        k: int(c) for k, c in binary.items() if c
    }


def verify_infinite_tests(data):
    """Finite sign tests for the square and all positive differences in gap."""
    assert {(p, j): c for (p, j), c in data.items() if p > 162} == {
        (170, 17): -6, (170, 10): -6, (168, 24): 20, (168, 7): 20,
    }
    assert all(0 < j <= 24 and p > 0 for p, j in data)
    assert sum(map(abs, data.values())) == 192_385_041_100
    diag = Counter()
    for (p, _), c in data.items():
        diag[p] += c
    assert diag[170] == -12
    assert 12*170**102 > sum(c*p**102 for p, c in diag.items() if c > 0)
    for m in range(7, 102):
        value = sum(c*p**m for p, c in diag.items())
        assert value and (value > 0) == (m <= 10 or 62 <= m <= 93)
    changes = {(p, j): (j-17)*c for (p, j), c in data.items()}
    assert changes[168, 24] == 140
    negative = [(p, j, -c) for (p, j), c in changes.items() if c < 0]
    assert all(p <= 168 and j <= 24 for p, j, _ in negative)
    assert sum(c*p**32*j for p, j, c in negative) < 140 * 168**32 * 24
    for m in range(7, 32):
        row = Counter()
        for (p, j), c in changes.items():
            row[j] += c*p**m
        assert row[24]*24**4 > sum(-c*j**4 for j, c in row.items() if c < 0)
        assert all(sum(c*j**g for j, c in row.items()) > 0 for g in range(1, 4))


def log_interval(a, b, n=125):
    """Bound log(a/b) by the positive odd series with geometric remainder."""
    x = Fraction(a-b, a+b)
    assert 0 < x < 1
    low = sum(2*x**(2*j+1)/(2*j+1) for j in range(n))
    high = low + 2*x**(2*n+1)/((2*n+1)*(1-x*x))
    return low, high


def verify_large():
    la, ua = log_interval(85, 84)
    lb, ub = log_interval(10, 3)
    ld, ud = log_interval(24, 17)
    al, ah = la/ud, ua/ld
    bl, bh = lb/ud, ub/ld
    assert Fraction(34, 1000) < al < ah < Fraction(35, 1000)
    assert 3 < bl < bh < 4 and ld > Fraction(1, 3)
    assert log_interval(17, 10)[0] > Fraction(1, 2)
    w = 9_124_123_008_845_976_162_137
    a = 313_127_523_033_601_313_438
    b = 31_855_876_565_148_404_924_514
    assert max(abs(w*al-a), abs(w*ah-a)) < Fraction(2, 10**22)
    assert max(abs(w*bl-b), abs(w*bh-b)) < Fraction(1, 2)
    assert w*bh < b-Fraction(29, 100) or w*bl > b+Fraction(29, 100)
    assert Fraction(27, 100*w) > Fraction(1, 10**23)
    # m >= 4000, q >= m/32. Bound the discarded terms relative to the
    # larger leading exponential, or to the negative one for adjacent gaps.
    assert 3*Fraction(10, 17)**125 + 2*10**10*Fraction(27, 28)**4000 < Fraction(1, 10**25)
    # Squared real-field constant for t=3, D=1, heights bounded by 3, 5, 4.
    assert (Fraction(14, 10)*30**6*3*5*4)**2 * 3**9 < 10**26
    assert log_interval(10, 1, 12)[1]*20 < 47
    assert 10**13*48*128 < 10**20
    return al, ah, bl, bh


# Each row gives an inclusive range of m and the true minimum gap.
exceptions = (
    (11, 11, 3), (12, 14, 4), (15, 21, 5), (22, 30, 4),
    (31, 40, 3), (41, 52, 2), (53, 61, 1), (94, 101, 1),
    (111, 130, 2), (142, 160, 3), (176, 189, 4), (210, 218, 5),
    (242, 247, 6), (274, 276, 7), (304, 305, 8), (334, 334, 9),
    (393, 393, 11),
)


def verify_small(data, bounds):
    al, ah, bl, bh = bounds
    override = {m: g for a, b, g in exceptions for m in range(a, b+1)}
    assert len(override) == 134
    tail = {(p, j): c*p**6 for (p, j), c in data.items()}
    for m in range(7, 4000):
        floor = (al*m-bh)//1
        assert floor == (ah*m-bl)//1
        predicted = max(0, floor+1)
        g = override.get(m, predicted)
        assert (g != predicted) == (m in override)
        row = [0]*25
        for p, j in tail:
            tail[p, j] *= p
            row[j] += tail[p, j]
        def margin(gap):
            return sum(c*j**gap for j, c in enumerate(row))
        assert margin(g) > 0
        if g:
            assert margin(g-1) < 0 and margin(0) < 0
        else:
            assert margin(1) > 0


def main():
    if not __debug__:
        raise RuntimeError("Assertions are required")
    data, binary = terms(Path(sys.argv[1]))
    if len(sys.argv) > 2:
        lines = Path(sys.argv[2]).read_text().splitlines()
        published = dict(tuple(map(int, x.split())) for x in lines[lines.index("b c")+1:])
        assert binary == published
    print(len(binary), "binary bases and", len(data), "nonzero margin coefficients", flush=True)
    verify_infinite_tests(data)
    verify_small(data, verify_large())
    print("The square intervals, positive-gap test and rational estimates passed.")
    print("Strict decisions on both sides of every threshold for 7 <= m < 4000.")
    print("134 exceptions to the rounding rule. The last is m = 393, gap = 11.")


if __name__ == "__main__":
    main()
