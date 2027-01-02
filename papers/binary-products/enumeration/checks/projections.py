"""Exact ranks of projections from symmetric counts to shifted diagonals and Whitney numbers."""
from collections import Counter
from fractions import Fraction
from functools import cache
from math import comb, factorial
from pathlib import Path


HERE = Path(__file__).resolve().parent


def read():
    table = {}
    for file in (HERE.parent/"inputs"/"upstream"/"coefficients.txt", HERE/"next_coefficients.txt"):
        for row in file.read_text().splitlines():
            d, i, j, c = map(int, row.split())
            assert c > 0 and (d, i, j) not in table
            table[d, i, j] = c
    assert all(table[d, j, i] == c for (d, i, j), c in table.items())
    return table


def coefficients(a):
    return [(i, (-1)**(a-i)*comb(a-1, i-1)) for i in range(1, a+1)]


@cache
def project(a, b, gap):
    """Column for one variable after scaling off the factorials.

    A gap of -1 requests the Whitney projection, up to a common sign.
    Other gaps correspond to (n,n+g), scaled by 2 for symmetry.
    """
    row = Counter()
    for i, x in coefficients(a):
        for j, y in coefficients(b):
            if gap >= 0:
                row[i*j] += x*y*(i**gap+j**gap)
            else:
                if i == 1:
                    row[j] += x*y
                if j == 1:
                    row[i] += x*y
    return {k: c for k, c in row.items() if c}


def subtract(dest, other, weight):
    for k, x in other.items():
        value = dest.get(k, 0) - weight*x
        if value:
            dest[k] = value
        else:
            dest.pop(k, None)


def kernel(pairs, gaps):
    basis = {}
    nullspace = []
    for a, b in pairs:
        vector = {(serial, -p): x for serial, g in enumerate(gaps) for p,x in project(a,b,g).items()}
        trace = {(a,b): Fraction(1)}
        while vector:
            pivot = min(vector)
            if pivot not in basis:
                basis[pivot] = vector, trace
                break
            other, used = basis[pivot]
            weight = Fraction(vector[pivot], other[pivot])
            subtract(vector, other, weight)
            subtract(trace, used, weight)
        else:
            nullspace.append(trace)
    return nullspace


def perturb(table, free):
    nulls = kernel(free, (0, -1))
    assert len(nulls) == 2
    delta = {}
    for (a, b), x in nulls[0].items():
        change = x*factorial(a-1)*factorial(b-1)/(1+(a != b))
        assert change.denominator == 1
        m = int(change)
        assert m%factorial(a-1) == m%factorial(b-1) == 0
        assert abs(m) < table[5, a-1, b-1]
        delta[a, b] = delta[b, a] = m
    assert delta[18, 7] == 128047474114560000
    for a in range(7,33):
        assert sum(Fraction((-1)**b*m, factorial(b-1))
                   for (u,b), m in delta.items() if u == a) == 0
    projected = Counter()
    for (a,b), m in delta.items():
        for i, x in coefficients(a):
            for j, y in coefficients(b):
                projected[i*j] += Fraction(m*x*y, factorial(a-1)*factorial(b-1))
    assert all(x == 0 for x in projected.values())
    print("Changing C5(17,6) by",delta[18,7],"is possible with",len(nulls[0]),"changed unordered cells.")


def main():
    if not __debug__:
        raise RuntimeError("Python assertions required")
    table = read()
    # A column of this display corresponds to one set of observations.
    cases = ((0,), (0, -1), (1,), (0, 1), (0, 1, -1), (1, 2))
    expected = {
        3: (7, [7]*6),
        4: (25, [23, 25, 25, 25, 25, 25]),
        5: (82, [65, 76, 70, 82, 82, 82]),
        6: (251, [169, 196, 177, 247, 250, 251]),
    }
    for d, (dimension, ranks) in expected.items():
        pairs = sorted((i+1, j+1) for k, i, j in table if d == k and i >= j)
        assert len(pairs) == dimension
        products = Counter({(min(i,j), max(i,j)): i*j for a,b in pairs
                            for i in range(1, a+1) for j in range(1, b+1)}.values())
        if d >= 4:
            assert (len(products), max(products.values())) == {4: (51, 3), 5: (125, 5), 6: (283, 7)}[d]
        exact = [dimension-len(kernel(pairs, gaps)) for gaps in cases]
        print("Rank", d, "unknowns", dimension, "ranks", exact, flush=True)
        assert exact == ranks
        if d == 5:
            perturb(table, [(a,b) for a,b in pairs if b > 6])
        if d == 6:
            assert len(kernel(pairs, (0,2))) == 2
            assert len(kernel(pairs, (0,1,2))) == 0


if __name__ == "__main__":
    main()
