"""Rank-seven conditional probability of a minimum of eight projective types.

All counts are exact integers, with the ordered rank-six binary tables
taken as inputs. See arguments/SevenBoundary.md for the infinite arguments.
"""

from collections import Counter
from fractions import Fraction as Q
from math import comb, factorial, lcm
from pathlib import Path


HERE = Path(__file__).resolve().parent


def eligible():
    """Cross-check the ordered binary table against the capacity refinement."""
    cells = {}
    for line in (HERE / "next_coefficients.txt").read_text().splitlines():
        d, i, j, n = map(int, line.split())
        assert d == 6 and n > 0 and 6 <= min(i, j) <= max(i, j) <= 63
        assert (i+1, j+1) not in cells
        cells[i+1, j+1] = n
    assert len(cells) == 490 and cells[8, 8] > 0
    assert all(cells[b, a] == n for (a, b), n in cells.items())
    joint = Counter()
    distinct = set()
    for line in (HERE / "next_joint.txt").read_text().splitlines():
        a, b, q, v = map(int, line.split())
        assert b <= q <= 64 and v > 0 and (a, b, q) not in distinct
        joint[a, b] += v
        distinct.add((a, b, q))
    assert len(distinct) == 3111 and joint == cells
    return {(a, b): v for (a, b), v in cells.items() if min(a, b) > 7}


def coefficients(cells):
    tables = Counter(), Counter()
    for (a, b), n in cells.items():
        coeff = Q(n, factorial(a)*factorial(b))
        tab = tables[min(a, b) > 8]
        for i in range(1, a+1):
            for j in range(1, b+1):
                tab[i*j, j] += coeff*comb(a, i)*comb(b, j)*(-1)**(a+b-i-j)
    scale = lcm(*(v.denominator for tab in tables for v in tab.values()))
    u, v = [{k: int(n*scale) for k, n in tab.items() if n} for tab in tables]
    return scale, u, v


def verify_terms(cells, scale, u, v):
    assert scale == 2_903_040 and (len(u), len(v)) == (400, 738)
    for a, b, coeff in ((12, 32, 2016), (12, 33, 63), (8, 47, 15120), (8, 48, 315)):
        assert scale*cells[a, b] == coeff*factorial(a)*factorial(b)
    assert {(p, j): c for (p, j), c in u.items() if p > 374} == {
        (384, 48): 315, (384, 8): 315,
    }
    assert {(p, j): c for (p, j), c in v.items() if p > 374} == {
        (396, 33): 63, (396, 12): 63, (384, 32): -63, (384, 12): -63,
    }
    assert all(p > 0 and 0 < j <= 48 for p, j in u.keys() | v.keys())
    diff = Counter(u)
    diff.subtract(v)
    assert sum(bool(c) for c in diff.values()) == 770
    assert sum(map(abs, diff.values())) == 20_077_790_945_710_112
    print(f"Common multiplier {scale}, 400 inside terms, 738 outside, 770 in the margin.")


def by_gap(tab, m):
    row = Counter()
    for (p, j), c in tab.items():
        row[j] += c*p**m
    return row


def fold_square(tab):
    out = Counter()
    for (p, _), c in tab.items():
        out[p] += c
    return out


def evaluate(tab, n):
    return sum(c*x**n for x, c in tab.items())


def growth_in_gap(u, v):
    """The sign of U(g+1)V(g) - U(g)V(g+1) is the sign of the probability jump."""
    cross = Counter()
    for (p, j), a in u.items():
        for (q, k), b in v.items():
            cross[p*q, j*k] += a*b*(j-k)
    terms = [(p, j, c) for (p, j), c in cross.items() if c]
    assert len(terms) == 47_029

    # At gap zero, combine by the shorter-side base and compare at m = 60.
    diag = fold_square(cross)
    assert max(diag) == 152064 and diag[152064] == 436590
    assert 436590*152064**60 > sum(-c*p**60 for p, c in diag.items() if c < 0)

    # On each block, a single positive corner dominates the total losses
    # at (60,1) and hence for every larger short side and positive gap.
    start = 0
    for top, end, weight in (
        (152064, 1584, 297675),
        (143616, 1632, 1666980),
        (138240, 1920, 3175200),
    ):
        block = [(p, j, c) for p, j, c in terms if start < j <= end]
        assert max(p for p, j, c in block) == top and cross[top, end] == weight
        assert weight*top**60*end > sum(-c*p**60*j for p, j, c in block if c < 0)
        start = end
    assert all(0 < j <= start for _, j, _ in terms)

    # For the small sides combine equal gap bases before comparison.
    falls = set()
    for m in range(9, 60):
        a = by_gap(u, m)
        b = by_gap(v, m)
        row = Counter()
        for j, x in a.items():
            for k, y in b.items():
                row[j*k] += x*y*(j-k)
        assert max(row) == 1920
        assert row[1920]*1920**7 > sum(-c*j**7 for j, c in row.items() if c < 0)
        for g in range(7):
            jump = evaluate(row, g)
            assert jump != 0
            if jump < 0:
                falls.add((m, g))
    assert falls == {(9, 0), (9, 1), (10, 0), (11, 0)}
    print("Only strict decreases in gap at m >= 9:", sorted(falls))


def growth_on_squares(u, v):
    """For g = 0 now advance both dimensions together."""
    cross = Counter()
    a, b = fold_square(u), fold_square(v)
    for p, x in a.items():
        for q, y in b.items():
            cross[p*q] += x*y*(p-q)
    assert max(cross) == 152064 and cross[152064] == -952560
    assert 952560*152064**55 > sum(c*p**55 for p, c in cross.items() if c > 0)
    for m in range(8, 55):
        jump = evaluate(cross, m)
        assert jump != 0 and (jump > 0) == (18 <= m <= 51)
    print("Square probability decreases to m = 18, rises to 52, then decreases forever.")


def greater_leader(m, g):
    """Equivalently g > x_m. The two sides cannot tie modulo 11."""
    return 5 * 32**m * 48**g > 33**(m+g)


def short_sides(cells, scale, u, v):
    # A fresh Stirling recurrence, independent of the power sums.
    stirling = [[1] + [0]*48]
    for _ in range(172):
        last = stirling[-1]
        stirling.append([0] + [last[k-1] + k*last[k] for k in range(1, 49)])

    thresholds = {}
    for lo, hi, gap in (
        (8, 10, 0), (11, 11, 3), (12, 12, 4), (13, 21, 5),
        (22, 27, 4), (28, 35, 3), (36, 72, 2), (73, 87, 3), (88, 88, 4),
    ):
        for m in range(lo, hi+1):
            thresholds[m] = gap
    thresholds[162] = 9
    exceptions = set()
    for m in range(8, 163):
        expected = next(g for g in range(11) if greater_leader(m, g))
        first = thresholds.get(m, expected)
        if expected != first:
            exceptions.add(m)
        row_u, row_v = by_gap(u, m), by_gap(v, m)
        for g in range(11):
            totals = [0, 0]
            for (a, b), count in cells.items():
                totals[min(a, b) > 8] += count * stirling[m][a] * stirling[m+g][b]
            win, loss = totals
            assert scale*win == evaluate(row_u, g)
            assert scale*loss == evaluate(row_v, g)
            assert win > 0 and win != loss and (win > loss) == (g >= first)
            if m == 162 and g == 9:
                assert 10**12 * win // (win+loss) == 500246877745
            if m == 52 and g == 0:
                assert 10**12 * win // (win+loss) == 428170617658
            if g < 5:
                ranges = {2: (36, 72), 3: (28, 87), 4: (22, 101)}
                lo, hi = ranges.get(g, (0, 0))
                assert (win > loss) == (m <= max(10, 8+g) or lo <= m <= hi)
            else:
                assert (win > loss) == (greater_leader(m, g) or (m, g) == (162, 9))
    assert exceptions == set(range(11, 65)) | set(range(73, 77)) | {88, 162}
    assert len(exceptions) == 60
    print("Direct Stirling comparison passed for m = 8..162, g = 0..10.")
    print("Exactly 60 clipped prediction exceptions. Final one at m = 162, gap nine.")


def larger_examples(cells):
    """Spot-check the analytic range with independent partition counts."""
    samples = {
        163: 10, 235: 16, 393: 28, 394: 29,
        1599: 128, 1600: 128, 2026: 163, 4000: 325,
    }
    needed = {i for m, g in samples.items() for i in (m, m+g-1, m+g)}
    blocks = {}
    last = [1] + [0]*48
    for n in range(1, max(needed)+1):
        last = [0] + [last[k-1] + k*last[k] for k in range(1, 49)]
        if n in needed:
            blocks[n] = last
    for m, g in samples.items():
        by_col = Counter()
        for (a, b), count in cells.items():
            by_col[b] += (1 if min(a, b) == 8 else -1)*count*blocks[m][a]
        for gap in (g-1, g):
            diff = sum(x*blocks[m+gap][j] for j, x in by_col.items())
            assert diff != 0 and (diff > 0) == greater_leader(m, gap) == (gap == g)
    print("Eight direct Stirling spot checks passed in the analytic range.")


def verify_correction(u, v):
    """Remainders measured against T = 63 * 384^m * 32^g."""
    def residual_bound(tab):
        total = Q()
        for (p, j), c in tab.items():
            if p > 374:
                continue
            if j <= 32:
                index = 9
            else:
                # Here g < m/12. Take the largest allowed real exponent,
                # then decrease m to 156 to avoid fractional powers.
                assert p**12*j < 384**12*32
                index = 13
            total += Q(abs(c), 63)*Q(p, 384)**156*Q(j, 32)**index
        return total

    win, loss = residual_bound(u), residual_bound(v)
    assert win < Q(1, 1000) and win+loss < Q(1, 4)
    assert Q(80, 11)*Q(6, 11)**9 < Q(1, 24)
    assert 1 - Q(1, 24) - Q(1, 4) > Q(2, 3)
    assert 1 + Q(3, 8)**9 + 5*Q(1, 4)**9 + Q(1, 4) < Q(4, 3)
    assert 5*Q(1, 4)**9 + win < Q(1, 500)
    assert not greater_leader(162, 9) and greater_leader(162, 10)
    assert 0 < 3*(33**171 - 5*32**162*48**9) < 2*32**171
    print("The margin correction lies between 2T/3 and 4T/3 at adjacent gaps from m = 162.")


def finite_separation():
    """For fixed gap, (Q-P)/T increases with m. Test its first positive value."""
    assert not greater_leader(163, 9) and greater_leader(163, 10)
    m = 163
    for g in range(9, 134):
        while greater_leader(m, g):
            m += 1
        assert m == 163 or greater_leader(m-1, g)
        assert 33**(m+g) > 32**m*(5*48**g + 3*32**g)
    print("Every lower rounding gap for m = 163..1599 has Q-P > 3T.")


def log_bounds(a, b, n=200):
    """Odd series at (a-b)/(a+b), including the geometric tail bound."""
    x = Q(a-b, a+b)
    assert 0 < x < 1
    low = sum(2*x**(2*j+1)/(2*j+1) for j in range(n))
    return low, low + 2*x**(2*n+1)/((2*n+1)*(1-x*x))


def infinite_separation():
    """Rational checks for the two analytic ranges of the lower gap."""
    ad, au = log_bounds(33, 32)
    bd, bu = log_bounds(5, 1)
    dd, du = log_bounds(16, 11)
    al, ah = ad/du, au/dd
    bl, bh = bd/du, bu/dd
    assert dd > Q(1, 3)
    assert Q(41, 500) < al < ah < Q(1, 12) and 4 < bl < bh < 5
    assert (al-Q(1, 13))*1600 > bh+1 and al*1600-bh-1 > 125
    assert ah*1599-bl < 134
    w = 560_469_449_745_968_458_334
    ja = 46_028_492_428_776_710_071
    jb = 2_407_410_064_219_147_471_251
    assert max(abs(w*al-ja), abs(w*ah-ja)) < Q(5, 10**22)
    assert jb-Q(1, 2) < w*bl < w*bh < jb+Q(1, 2)
    assert w*bh < jb-Q(36, 100) or jb+Q(36, 100) < w*bl
    assert (Q(36, 100)-10**20*Q(5, 10**22))/w > Q(5, 10**22)
    assert 5*Q(3, 2)**125*dd*Q(5, 10**22) > 3

    # Bugeaud, Mignotte and Siksek, Theorem 9.4 in degree one.
    for base, height in ((5, 2), (33, 4), (16, 3)):
        assert log_bounds(base, 1)[1] < height
    assert (Q(7, 5)*30**6*24)**2 * 3**9 < (4*10**12)**2
    assert 20*log_bounds(10, 1)[1] < 47
    assert 80*4*10**12*48 < 10**20
    assert log_bounds(3, 2)[0] > Q(1, 3)
    print("Rational checks for m >= 1600 passed, including the real-field constants.")


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    cells = eligible()
    assert len(cells) == 375
    print("490 ordered cells agree with 3111 capacity entries, 375 eligible cells.")
    scale, u, v = coefficients(cells)
    verify_terms(cells, scale, u, v)
    growth_in_gap(u, v)
    growth_on_squares(u, v)
    short_sides(cells, scale, u, v)
    verify_correction(u, v)
    larger_examples(cells)
    finite_separation()
    infinite_separation()


if __name__ == "__main__":
    main()
