"""List the fair-sign relations of mass above 3/16 and compare their terms.

Exact integers and rationals throughout. The sizes are those of the listed
terms, not of the singularity probability. The lower bound at the end is a
finite one. Run with Python 3.10+ using only the standard library.
"""

from argparse import ArgumentParser
from fractions import Fraction
from functools import lru_cache
from math import comb, gcd, log10


CUTOFF = Fraction(3, 16)


def central(size):
    return Fraction(comb(size, size // 2), 2**size)


def ways(size, total):
    if abs(total) > size or (total + size) % 2:
        return 0
    return comb(size, (size + total) // 2)


def two_magnitudes(p, u, q, v):
    """Mass of p on u labels and q on v labels, for coprime p > q."""
    span = range(-min(u // q, v // p), min(u // q, v // p) + 1)
    return Fraction(sum(ways(u, q * i) * ways(v, p * i) for i in span), 2 ** (u + v))


def lines(cutoff=CUTOFF):
    """Closed lines of mass at least the cutoff, as (p, u, q, v, mass).

    Two unequal magnitudes leave four targets for the other s-2 signs, which
    bounds s. A nonzero common value of the two block sums needs p<=v, q<=u.
    With p=v or q=u the only such values are the extreme ones. Then closure
    needs a success with both block sums zero as well, or a free block.
    """
    found = []
    size = 2
    while central(size) >= cutoff:
        found.append((1, size, 0, 0, central(size)))
        size += 2
    size = 3
    while True:
        rest = size - 2
        top = sorted((comb(rest, i) for i in range(rest + 1)), reverse=True)[:4]
        if Fraction(sum(top), 4 * 2**rest) < cutoff:
            break
        for u in range(1, size):
            v = size - u
            for p in range(2, v + 1):
                for q in range(1, min(p - 1, u) + 1):
                    if gcd(p, q) > 1:
                        continue
                    mass = two_magnitudes(p, u, q, v)
                    if mass >= cutoff and spans(p, u, q, v):
                        found.append((p, u, q, v, mass))
        size += 1
    return sorted(found, key=lambda r: (-r[4], r[1] + r[3]))


def spans(p, u, q, v):
    """Whether the successful words span the hyperplane of the relation."""
    free_u = free_v = moved = False
    for i in range(-u, u + 1):
        if ways(u, q * i) and ways(v, p * i):
            free_u |= abs(q * i) < u
            free_v |= abs(p * i) < v
            moved |= i != 0
    # Differences inside each block, and one word with nonzero block sums.
    return moved and (free_u or u == 1) and (free_v or v == 1)


def label(line):
    p, u, q, v, _ = line
    return f"{p}^{u}" + (f" {q}^{v}" if v else "")


def coefficient(line):
    """The number of placements on both sides is this times binom(n, size)."""
    p, u, q, v, _ = line
    return 2 ** (u + v) * comb(u + v, u)


def term(line, n):
    size = line[1] + line[3]
    return coefficient(line) * comb(n, size) * line[4] ** n


def quarter_polynomial(n, corank_one=False):
    """The polynomial at base 1/4 before any exclusion."""
    e = 0 if corank_one else 1
    return (
        160 * comb(n, 5) + 24 * (e - 4) * comb(n, 4)
        + 8 * (e - 3) * comb(n, 3) - 8 * comb(n, 2) ** 2
    )


def exceeds(line, limit=3000):
    """Sizes up to the limit where the term exceeds (4/3) n^5 / 4^n."""
    ratio = 4 * line[4]
    size = line[1] + line[3]
    a, b = 3 * coefficient(line), 4
    power, base = 1, 1
    result = []
    for n in range(1, limit + 1):
        power *= ratio.numerator
        base *= ratio.denominator
        if a * comb(n, size) * power > b * n**5 * base:
            result.append(n)
    # The quotient of consecutive ratios is decreasing in n, so none follow.
    assert Fraction(limit + 1, limit + 1 - size) * ratio < 1
    return result


def digits(value):
    return log10(value.numerator) - log10(value.denominator)


@lru_cache(None)
def joint(j, common, agree):
    """Successes for sums on ten and j labels sharing `common` labels.

    The two sign choices agree on `agree` of these. The count is over the
    10+j-common signs involved.
    """
    other = common - agree
    return sum(
        ways(agree, x) * ways(other, y) * ways(10 - common, -x - y) * ways(j - common, y - x)
        for x in range(-agree, agree + 1)
        for y in range(-other, other + 1)
    )


def ten_label_bound(n):
    """Return E, B with Pr(a ten-label sum vanishes, none on 2, 4, 6, 8) >= B.

    E is the expected number of vanishing signed sums of ten rows or columns.
    B subtracts all pairs of these and all pairs with a shorter sum. Across
    sides the common corner costs at most the smaller of its two row tests.
    """
    scale = 20 * n  # Everything is an integer divided by 2**scale.
    tens = 2**9 * comb(n, 10)
    expected = 2 * tens * (252**n << 10 * n)
    loss = 0
    for j in (2, 4, 6, 8, 10):
        same = 0  # Twice the sum over pairs on one side when j < 10.
        for common in range(j + 1):
            for agree in range(common + 1):
                if j == common == 10 and agree in (0, 10):
                    continue
                pairs = (
                    tens * comb(10, common) * comb(max(n - 10, 0), j - common)
                    * comb(common, agree) * 2 ** (j - common)
                )
                same += pairs * joint(j, common, agree) ** n << (10 - j + common) * n
        half = comb(j, j // 2)
        corner = min(Fraction(252, 2**10) ** j, Fraction(half, 2**j) ** 10)
        cross = (
            Fraction(tens * 2 ** (j - 1) * comb(n, j)) * corner
            * 252 ** (n - j) * half ** (n - 10) * 2 ** (20 * j)
        )
        assert cross.denominator == 1
        cross = cross.numerator << (10 - j) * n
        # `same` carries a factor two for the reversal of the second sum.
        loss += Fraction(same, 1) + 2 * cross if j < 10 else Fraction(same, 2) + cross
    return expected, loss, scale


def lower_ratio(n):
    expected, loss, _ = ten_label_bound(n)
    return 1 - Fraction(loss) / expected


def beats_quarter(n):
    """Whether the finite lower bound exceeds (4/3) n^5 / 4^n."""
    expected, loss, scale = ten_label_bound(n)
    return 3 * (expected - loss) > 4 * n**5 << (scale - 2 * n)


def table(sizes):
    rows = [
        (label(l), l[4], coefficient(l), l[1] + l[3], [digits(term(l, n)) for n in sizes])
        for l in lines() if l[4] > CUTOFF
    ]
    quarter = [digits(Fraction(quarter_polynomial(n), 4**n)) for n in sizes]
    return rows, quarter


def main():
    parser = ArgumentParser(description=__doc__.splitlines()[0])
    parser.add_argument("sizes", nargs="*", type=int, default=[20, 100, 1000, 10000])
    parser.add_argument("--bound", action="store_true", help="check the finite bound at 25<=n<=1849")
    args = parser.parse_args()
    rows, quarter = table(args.sizes)
    print("decimal logarithms at n =", *args.sizes)
    for name, mass, count, size, values in rows:
        print(f"{name:10} {str(mass):12} {count:6} C(n,{size})", *(f"{x:.2f}" for x in values))
    print("all terms at 1/4, singularity:", *(f"{x:.2f}" for x in quarter))
    for line in lines():
        if CUTOFF < line[4] < Fraction(1, 4):
            where = exceeds(line)
            shown = f"{where[0]}..{where[-1]}" if where else "never"
            assert not where or where == list(range(where[0], where[-1] + 1))
            print(f"{label(line):10} exceeds (4/3)n^5/4^n for n = {shown}")
    if args.bound:
        assert all(beats_quarter(n) for n in range(25, 1850))
        print("largest relative loss for 40<=n<=1849:",
              f"{max(float(1 - lower_ratio(n)) for n in range(40, 1850)):.3g}")


if __name__ == "__main__":
    main()
