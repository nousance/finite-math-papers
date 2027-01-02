"""Independent integer checks of the rank-six boundary and probability jumps.

Use the ordered reduced-table counts as inputs. Evaluate label partitions by
recurrence, recover the two spectra by interpolation, and check the boundary
on the original counts without computing any floating point logarithms.
"""

from collections import Counter, deque
from fractions import Fraction as Q
from itertools import islice
from math import factorial
from pathlib import Path


ROOT = Path(__file__).resolve().parents[1]
BASES = range(1, 25)


def cells():
    raw = (ROOT / "inputs/upstream/coefficients.txt").read_text().splitlines()
    records = [tuple(map(int, line.split())) for line in raw]
    assert len(records) == len({(d, i, j) for d, i, j, _ in records}) == 220
    assert sum(d == 5 for d, *_ in records) == 157
    c = {(i+1, j+1): v for d, i, j, v in records if d == 5 and min(i, j) >= 6}
    assert len(c) == 104 and c[7, 7] > 0
    assert all(a <= 24 and v == c[b, a] > 0 for (a, b), v in c.items())
    return c


def partitions():
    """Successive rows S(n, k) through k = 24."""
    row = [1] + [0] * len(BASES)
    while True:
        yield row
        row = [0] + [row[k-1] + k*row[k] for k in BASES]


def interpolate(values):
    """Recover integer coefficients of sum c_j j^n from n = 1,...,24.

    For the coefficient at i apply the product of shift-minus-j operators
    over all j except i, then divide by i times the product of i-j.
    """
    assert len(values) == len(BASES)
    for i in BASES:
        line = values
        divisor = i
        for j in BASES:
            if j != i:
                line = [b-j*a for a, b in zip(line, line[1:])]
                divisor *= i-j
        c, rem = divmod(line[0], divisor)
        assert rem == 0
        yield c


def spectrum(c, inside):
    """Interpolate both axes before substituting n = m + g."""
    blocks = list(islice(partitions(), 1, 25))
    selected = [(a, b, v) for (a, b), v in c.items() if (min(a, b) == 7) == inside]
    by_row = [
        list(interpolate([23040*sum(w*x[a]*y[b] for a, b, w in selected) for y in blocks]))
        for x in blocks
    ]
    return {
        (i*j, j): z
        for j, column in zip(BASES, zip(*by_row))
        for i, z in zip(BASES, interpolate(column)) if z
    }


def check_spectra(u, v):
    assert len(u) == 189 and len(v) == 282
    diff = Counter(u)
    diff.subtract(v)
    diff = {k: c for k, c in diff.items() if c}
    assert len(diff) == 296 and sum(map(abs, diff.values())) == 192_385_041_100
    assert {(p, j): c for (p, j), c in diff.items() if p > 162} == {
        (168, 24): 20, (168, 7): 20, (170, 17): -6, (170, 10): -6,
    }
    assert all(0 < j <= 24 and 0 < p <= 170 for p, j in diff)
    print("Two-axis interpolation verified the 296 margin terms and their norm.")


def jumps(u, v):
    """Sign of U(g+1)V(g) - U(g)V(g+1) for every m >= 8 and g >= 0."""
    cross = Counter()
    for (p, j), a in u.items():
        for (q, k), b in v.items():
            cross[p*q, j*k] += a*b*(j-k)
    terms = [(p, j, c) for (p, j), c in cross.items() if c]
    assert len(terms) == 10132
    # At gap zero, group by the shorter-side base.
    diag = Counter()
    for p, _, c in terms:
        diag[p] += c
    assert max(diag) == 28560 and diag[28560] == 960
    assert 960*28560**58 > sum(-c*p**58 for p, c in diag.items() if c < 0)

    # Each rectangle of exponents has a single positive term dominating
    # all losses in that rectangle at m = 58, g = 1.
    lower = 0
    for top, upper, coeff in ((28560, 408, 840), (27216, 432, 3600), (26880, 480, 4800)):
        block = [(p, j, c) for p, j, c in terms if lower < j <= upper]
        assert max(p for p, j, c in block) == top and cross[top, upper] == coeff
        loss = sum(-c*p**58*j for p, j, c in block if c < 0)
        assert coeff*top**58*upper > loss
        lower = upper
    assert all(0 < j <= lower for _, j, _ in terms)

    # For smaller m combine equal gap bases. Strict at g = 6 and beyond.
    drops = set()
    for m in range(8, 58):
        row = Counter()
        for p, j, c in terms:
            row[j] += c*p**m
        assert row[480]*480**6 > sum(-c*j**6 for j, c in row.items() if c < 0)
        for g in range(6):
            delta = sum(c*j**g for j, c in row.items())
            assert delta != 0
            if delta < 0:
                drops.add((m, g))
    assert drops == {(m, 0) for m in range(8, 13)} | {(8, 1), (9, 1)}
    print("Actual conditional probability strictly decreases at", sorted(drops))
    print("It is constant for m = 7 and strictly increases at all remaining steps.")


def exceptions():
    """Read the advertised table from the note to catch transcription errors."""
    body = (ROOT / "arguments/Rounding.md").read_text()
    out = {}
    for line in body.splitlines():
        if out and not line.startswith("|"):
            break
        if not line.startswith("| ") or not line[2:3].isdigit():
            continue
        cells = [x.strip() for x in line.strip("|").split("|")]
        assert len(cells) == 6
        for key, value in zip(cells[::2], cells[1::2]):
            if not key:
                assert not value
                continue
            ends = list(map(int, key.split("–")))
            assert len(ends) <= 2 and 7 <= ends[0] <= ends[-1] <= 393
            for m in range(ends[0], ends[-1]+1):
                assert m not in out
                out[m] = int(value)
    assert len(out) == 134
    return out


def boundary(c):
    """Bracket the threshold by direct partition counts and integer powers."""
    actual = {}
    found = {}
    # The zero-truncated prediction is the first g with P > Q. Update
    # the ratio multiplicatively and check both inequalities explicitly.
    g = 0
    p, q = 10 * 84**6, 3 * 85**6
    parts = partitions()
    window = deque(islice(parts, 7, 167), maxlen=160)
    for m in range(7, 4000):
        p *= 84
        q *= 85
        while p < q:
            p *= 24
            q *= 17
            g += 1
        assert p > q and (g == 0 or 17*p < 24*q)
        assert g < len(window)
        # Sum over row types first. The fixed positive (7,7) cell
        # establishes a positive conditioning mass for all dimensions.
        by_col = Counter()
        for (a, b), v in c.items():
            by_col[b] += (1 if min(a, b) == 7 else -1)*v*window[0][a]

        def margin(gap):
            return sum(v*window[gap][b] for b, v in by_col.items())

        if m <= 393:
            first = next(z for z in range(len(window)) if margin(z) > 0)
            assert all(margin(z) < 0 for z in range(first))
            if m <= 12:
                assert first <= 6
                assert all(margin(z) > 0 for z in range(first, 7))
            if first != g:
                found[m] = first
        else:
            assert 0 < g and margin(g-1) < 0 < margin(g)
            first = g
        actual[m] = first
        window.append(next(parts))
    assert found == exceptions()
    assert actual[393] == actual[394] == 11 and actual[597] == 17
    assert all(actual[m+1] - actual[m] in (0, 1) for m in range(394, 3999))
    print("Direct Stirling counts verified all 134 exceptions and all decisions for 7..3999.")


def logs(a, b):
    """Enclose log(a/b) by the series for -log(1-x) with x in (0,1)."""
    x = Q(a-b, a)
    assert 0 < x < 1
    low = sum(x**k/k for k in range(1, 451))
    return low, low + x**451/(451*(1-x))


def logarithms():
    ld, ud = logs(24, 17)
    a1, a2 = logs(85, 84)
    b1, b2 = logs(10, 3)
    al, ah = a1/ud, a2/ld
    bl, bh = b1/ud, b2/ld
    assert ld > Q(1, 3) and Q(34, 1000) < al < ah < Q(35, 1000) and 3 < bl < bh < 4
    assert 204*al > 7
    assert (al-Q(1, 32))*4000 > bh+1 and ah < 1
    w = 9_124_123_008_845_976_162_137
    na, nb = round(w*al), round(w*bl)
    assert max(abs(na-w*al), abs(na-w*ah)) < Q(2, 10**22)
    assert nb-Q(1, 2) < w*bl < w*bh < nb+Q(1, 2)
    assert w*bh < nb-Q(29, 100) or w*bl > nb+Q(29, 100)
    assert (Q(29, 100)-10**20*Q(2, 10**22))*ld*Q(17, 24)/w > Q(1, 10**24)
    assert 3*Q(10, 17)**125 + 2*10**10*Q(27, 28)**4000 < Q(1, 10**25)

    # Verify the modified heights by reducing their logarithms to factors <= 2.
    l2 = logs(2, 1)[1]
    for n, bound in ((10, 3), (85, 5), (24, 4)):
        k = n.bit_length()-1
        assert k*l2+logs(n, 2**k)[1] < bound
    assert 20*(3*l2+logs(10, 8)[1]) < 47
    assert (Q(7, 5)*30**6*60)**2*3**9 < 10**26
    assert 128*10**13*48 < 10**20
    assert logs(17, 10)[0] > Q(1, 2) and logs(28, 27)[0] > Q(1, 28)
    assert 2*(3+2*10**10)*128 < 10**20
    print("Independent logarithm enclosures and the real-field constants passed.")


def uniform_approximation(c):
    """Check the coefficient and occupancy inequalities used in arguments/Rounding.md."""
    tails = [Q(), Q()]
    for (a, b), count in c.items():
        coeff = Q(23040*count, factorial(a)*factorial(b))
        if a*b > 162:
            assert (min(a, b), max(a, b), coeff) in ((7, 24, 20), (10, 17, 6))
            continue
        tails[min(a, b) != 7] += coeff*Q(a*b, 162)**394/20
    assert tails[0] < 5 and tails[1] < Q(7, 2)
    e = Q(27, 28)**394
    assert 31*Q(23, 24)**394 < 3*e and 27*Q(16, 17)**394 < e
    assert 17*e < 1 and Q(7, 2)/(1-3*e) < 4
    print("Uniform four-leader probability bound passed at m = 394.")


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    c = cells()
    u, v = spectrum(c, True), spectrum(c, False)
    check_spectra(u, v)
    jumps(u, v)
    logarithms()
    uniform_approximation(c)
    boundary(c)


if __name__ == "__main__":
    main()
