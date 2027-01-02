"""Cross-check complete rank slices and derive the unrestricted square formula."""
from collections import Counter
from fractions import Fraction
from math import comb, factorial, lcm
from pathlib import Path
import sys


def partitions(n):
    s = [[1] + [0]*n]
    for _ in range(n):
        t = s[-1]
        s.append([0] + [t[i-1] + i*t[i] for i in range(1, n+1)])
    return s


def exponential(c):
    # S(n+1,i+1) = sum_x u(i,x) x^n for all n >= 0.
    def u(i, x):
        return Fraction((-1)**(i+1-x), factorial(x-1)*factorial(i+1-x))

    terms = Counter()
    for (i, j), count in c.items():
        for x in range(1, i+2):
            for y in range(1, j+2):
                terms[x*y] += count*u(i, x)*u(j, y)
    scale = lcm(*(v.denominator for v in terms.values()))
    return scale, {b: int(w*scale) for b, w in terms.items() if w}


def whitney_powers(path):
    # Independently recover the two exponential expansions by applying
    # shift polynomials to the first 64 values, one base at a time.
    weights = [tuple(map(int, line.split())) for line in
               (path / "whitney6.txt").read_text().splitlines()]
    s = partitions(128)
    powers = {}
    for k in (1, 2):
        sequence = [sum(s[n+1][v[0]]*v[k] for v in weights) for n in range(128)]
        terms = {}
        for x in range(1, 65):
            values = sequence[:64]
            denominator = 1
            for y in range(1, 65):
                if x == y:
                    continue
                values = [b-y*a for a, b in zip(values, values[1:])]
                denominator *= x-y
            if values[0]:
                terms[x] = Fraction(values[0], denominator)
        for n, expected in enumerate(sequence):
            assert expected == sum(w*x**n for x, w in terms.items())
        powers[k] = terms
        print(f"Whitney kind {k}, {len(terms)} nonzero bases")
    bases = sorted(powers[1].keys() | powers[2].keys(), reverse=True)
    (path / "powers6.txt").write_text("".join(
        f"{x} {powers[1].get(x, 0)} {powers[2].get(x, 0)}\n" for x in bases
    ))


def main(path):
    if not __debug__:
        raise RuntimeError("Python assertions required")
    tables = {}
    for d in range(7):
        c = {}
        for line in (path / f"coefficients{d}.txt").read_text().splitlines():
            rank, i, j, value = map(int, line.split())
            assert rank == d and (i, j) not in c and d <= min(i, j) <= max(i, j) < 2**d
            c[i, j] = value
        tables[d] = c

    # For fixed width j <= 6 rank never exceeds 6. All ways of
    # choosing i distinct nonzero row types, allowing repeated or zero
    # columns, are counted once. This also includes width zero.
    s = partitions(65)
    for j in range(7):
        row_totals = Counter()
        for c in tables.values():
            for (i, k), value in c.items():
                row_totals[i] += value*s[j+1][k+1]
        for i in range(64):
            assert row_totals[i] == comb(2**j-1, i)*factorial(i)
    for n in range(1, 7):
        signed = 0
        for d in range(n+1):
            for line in (path / f"whitney{d}.txt").read_text().splitlines():
                a, first, second = map(int, line.split())
                signed += (-1)**d * first*s[n+1][a]
        assert signed == 0
    print("Verified all reduced-height totals for widths 0 through 6 and alternating Whitney sums.")

    whitney_powers(path)
    scale, terms = exponential(tables[6])
    s = partitions(2*len(terms)+1)
    print(f"Binary rank six on squares, {len(terms)} nonzero bases, denominator {scale}")
    print("Leading terms", sorted(terms.items(), reverse=True)[:4])
    for n in range(2*len(terms)):
        t = s[n+1]
        total = sum(count*t[i+1]*t[j+1] for (i, j), count in tables[6].items())
        assert total * scale == sum(w*b**n for b, w in terms.items())
        if 6 <= n <= 10:
            print(f"Binary square rank six n={n}, count {total}")
    (path / "square6.txt").write_text(
        f"denominator {scale}\n" +
        "".join(f"{b} {terms[b]}\n" for b in sorted(terms, reverse=True))
    )


if __name__ == "__main__":
    main(Path(sys.argv[1]))
