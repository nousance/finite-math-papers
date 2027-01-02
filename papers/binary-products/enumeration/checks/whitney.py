"""Bridge the tables to the published Whitney computations without executing external code.

The two optional input certificates are the JSON files in Grigoryants's
whitney-replay archive. The dimension-ten and -eleven checks use Theorems
1 and 2 of his December 2026 preprint, arXiv:2612.20979v1, page 2.
"""
from collections import Counter, defaultdict
from fractions import Fraction
from math import factorial
from pathlib import Path
import json
import sys


def read(path):
    for line in path.read_text().splitlines():
        yield tuple(map(int, line.split()))


def compare_cells(d, basic, pointed, direct, closed):
    n = 2**d-1
    support = Counter()
    hist = defaultdict(Counter)
    profile = defaultdict(Counter)
    count = Counter()
    for rank, i, weight, *numbers in read(pointed):
        if rank != d:
            continue
        assert len(numbers) == n-d+1
        bases = numbers[0]
        mu = sum(x*(-1)**t for t, x in enumerate(numbers))
        assert bases >= mu > 0 and weight > 0
        hist[mu, bases][i] += weight
        profile[mu, bases][tuple(numbers)] += weight
        support[i] += weight
        for j, x in enumerate(numbers, d):
            count[i, j] += Fraction(factorial(i)*factorial(j)*weight*x, factorial(d)*bases)
    got = {(i, j): x for (i, j), x in count.items() if x}
    by_cells = {(i, j): x for r, i, j, x in read(basic) if r == d}
    assert got == by_cells
    printed = []
    for i in range(d, n+1):
        w = sum(Fraction((-1)**(j-d)*count[i, j], factorial(j)) for j in range(d, n+1))
        via_basis = sum(Fraction(factorial(i)*h[i]*mu, factorial(d)*b) for (mu, b), h in hist.items())
        assert w == via_basis and w.denominator == 1
        printed.append(int(w))
    cells = sum(len(h) for h in hist.values())
    if direct is not None:
        cert = direct[str(d)]
        assert [support[i] for i in range(d, n+1)] == cert["supports_by_size"]
        assert sorted([a, b, *(h[i] for i in range(d, n+1))] for (a, b), h in hist.items()) == sorted(cert["weight_histogram"])
        assert printed == list(map(int, cert["stirling_coefficients"]))
        assert printed == list(map(int, closed["ranks"][str(d)]["stirling_coefficients"]))
    collisions = {k: v for k, v in profile.items() if len(v)>1}
    if d == 5:
        assert (len(hist), cells, sum(support.values())) == (128, 509, 2_146_917_161)
        assert set(collisions) == {(25, 69)}
        assert dict(hist[25, 69]) == {11: 11_385}
        pairs = {v[:5]: w for v, w in profile[25, 69].items() if not any(v[5:])}
        assert pairs == {(69, 70, 34, 9, 1): 3105, (69, 71, 35, 9, 1): 8280}
        # Given the other profiles, transposition fixes the split.
        other = sum(Fraction(h[11]*next(iter(profile[key]))[1], key[1])
                    for key, h in hist.items() if key != (25, 69))
        total = Fraction(count[6, 11]*factorial(5), factorial(11)*factorial(6))
        assert 69*(total-other)-70*11_385 == 8280
    else:
        assert d == 4 and not collisions
        assert (len(hist), cells, sum(support.values())) == (19, 50, 31_462)
    print(f"Rank {d}: {len(hist)} classes in {cells} cells, {len(printed)} coefficients, {len(collisions)} collision(s).")


def check_six(table):
    values = Counter()
    for d, i, j, weight in read(table):
        assert d == 6 and weight % factorial(j) == 0
        values[i+1] += (-1)**(j-d) * (weight//factorial(j))
    assert min(values) == 7 and max(values) == 64
    row = [1]+[0]*64
    for n in range(12):
        row = [0]+[row[i-1]+i*row[i] for i in range(1, 65)]
        w = sum(row[i]*v for i, v in values.items())
        if n == 10:
            assert w == 391_868_440_890_003
        if n == 11:
            assert w == 35_316_830_041_947_300
        if n >= 10:
            print(f"Rank 6, n={n}: {w:,}")


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) not in (4, 5):
        raise SystemExit("Run with basic table, profiles, rank-six table and optional certificate directory")
    direct = closed = None
    if len(sys.argv) == 5:
        data = Path(sys.argv[4])
        direct = json.loads((data/"direct-certificate.json").read_text())
        closed = json.loads((data/"certificate.json").read_text())
    for rank in (4, 5):
        compare_cells(rank, Path(sys.argv[1]), Path(sys.argv[2]), direct, closed)
    if direct is not None:
        print("Both external certificates matched, including the entire direct histogram.")
    check_six(Path(sys.argv[3]))
