"""Finite support tests for exceptional weighted graph configurations.

Use a common denominator for each alphabet. All rank and energy checks below
use integer arithmetic. The probability estimates are proved in the manuscript.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import comb

from .switching import rank


def witnesses(support, unit):
    xs = sorted({unit-x for x in support if x != unit})
    maximum = unit**2 // min(x*x for x in xs)
    for length in range(1, maximum+1):
        for v in combinations_with_replacement(xs, length):
            if sum(v) == unit and sum(x*x for x in v) == unit**2:
                yield v


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def exceptional(unit, alphabet, w, forms, sizes, outside):
    basis = [tuple(int(i == j)*unit for j in range(w)) for i in range(w)]
    cols = [e for e, k in zip(basis, sizes, strict=True) for _ in range(k)] + list(forms)
    n = len(cols)
    assert all(sum(x) == unit and dot(x, x) == unit**2 for x in cols)
    inside = [[unit**2-dot(x, y) for x in cols] for y in cols]
    assert all(x in {unit*c for c in alphabet} for row in inside for x in row)
    assert rank(inside, None) == w
    z = sum(inside[i][j] != unit**2 for i, j in combinations(range(n), 2))
    operator = [
        [sum(x[i]*x[j] for x in cols) for j in range(w)]
        for i in range(w)
    ]
    # Multiply both sides of the frame identity by w^2 times the fourth
    # power of the common denominator, to avoid division.
    energy = sum(
        (w*operator[i][j]-int(i == j)*n*unit**2)**2
        for i, j in product(range(w), repeat=2)
    )
    pairs = sum(
        unit**4-dot(x, y)**2 for x, y in product(cols, repeat=2) if dot(x, y)
    )
    assert energy + w**2*pairs == (w*(n+2*z)-n*n)*w*unit**4
    assert pairs > 0
    # A clique on the remaining vertices makes the Schur complement
    # nonsingular, independently of any probabilistic input.
    matrix = [r+[unit**2]*outside for r in inside]
    for i in range(outside):
        matrix.append([unit**2]*n+[int(i != j)*unit**2 for j in range(outside)])
    assert rank(matrix, None) == outside+w
    repeated = len(matrix)-len(set(map(tuple, matrix)))
    assert repeated == n-w-len(set(forms))
    assert repeated < n-w
    return z


def main():
    for alphabet in ((0, 1), (-1, 0, 1), (0, 1, 2), (-3, 0, 1, 4)):
        assert list(witnesses(alphabet, 1)) == [(1,)]
    alphabet = (0, 1, 3, 4)
    found = list(witnesses(alphabet, 3))
    print("Solutions with denominator 3 after deleting zero coordinates", found)
    assert (-1, 2, 2) in found
    assert all(len(x) >= 3 for x in found if x != (3,))
    stats = Counter()
    for w in range(3, 7):
        for where in combinations(range(w), 3):
            for neg in where:
                x = tuple(0 if i not in where else (-1 if i == neg else 2) for i in range(w))
                sizes = tuple(2+(i+neg) % 3 for i in range(w))
                for outside in (0, 1, 3):
                    z = exceptional(3, alphabet, w, [x], sizes, outside)
                    assert z == sum(comb(s, 2) for s in sizes) + sum(sizes[i] for i in where)
                    assert z - sum(comb(s, 2) for s in sizes) >= 2*min(sizes)
                    stats["one_extra"] += 1
        # Three orthogonal noncoordinate types share one rotated basis.
        triples = tuple(tuple((-1 if i == j else 2) if j < 3 else 0 for j in range(w))
                        for i in range(3))
        for count in (1, 2):
            exceptional(3, alphabet, w, triples*count, [3]*w, 2)
            stats["several_extra"] += 1
    print("Checked exact ranks, repeated types and the frame identity", dict(stats))


if __name__ == "__main__":
    main()
