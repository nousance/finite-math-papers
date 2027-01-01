"""Exact finite checks for support costs and the pair representation.

The reciprocal designs use rings of composite order as well as fields.
No floating-point rank or spectral threshold is needed. For the small
masks ranks over the rationals are computed by division-free elimination.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import gcd

from .switching import rank


def affine(t, size):
    # The common shift symmetry lets us check intersections against the zero map.
    assert all(gcd(i, size) == 1 for i in range(1, t))
    maps = [tuple((a*i+b) % size for i in range(t))
            for a, b in product(range(size), repeat=2)]
    assert len(set(maps)) == size**2
    same = Counter(line.count(0) for line in maps)
    assert same[t] == 1 and same[1] == t*(size-1) and set(same) <= {0, 1, t}
    assert same[0] + same[1] + same[t] == size**2
    # For columns indexed by the maps, each site sums over its symbols to
    # the same ones vector. A modular minor attains this upper rank bound.
    if size <= 11:
        rows = [[int(line[i] == y) for line in maps]
                for i in range(t) for y in range(size)]
        assert rank(rows, 1009) == t*size-t+1
    return same[1]


def pair_graph(m, n):
    # Use all multisets of n pairs of distinct labels.
    labels = list(map(frozenset, combinations(range(m), 2)))
    examples = 0
    for assignment in combinations_with_replacement(labels, n):
        active = set().union(*assignment)
        incidence = [[int(i in p) for i in active] for p in assignment]
        gram = [[len(p & q) for q in assignment] for p in assignment]
        r = rank(incidence, None)
        assert rank(gram, None) == r
        assert len(active) <= 2*r
        assert len(set(assignment)) == len(set(map(tuple, gram)))
        d2 = sum(sum(i in p for p in assignment)**2 for i in active)
        norm2 = sum(x**2 for row in gram for x in row)
        assert 4*n*n <= len(active)*d2 <= len(active)*norm2
        assert r*norm2 >= 4*n*n
        # The difference counts two per ordered pair of identical types.
        assert norm2-d2 == 2*sum(v*v for v in Counter(assignment).values())
        examples += 1
    return examples


def small_corners(n):
    # Defect is scaled by two, so entries 0,1,2 have costs 0,1,5.
    pairs = list(combinations(range(n), 2))
    stats = Counter()
    h = [[2*int(i == j) for j in range(n)] for i in range(n)]
    for word in product(range(3), repeat=len(pairs)):
        for (i, j), c in zip(pairs, word, strict=True):
            h[i][j] = h[j][i] = c
        g = rank(h, None)
        classes = Counter(map(tuple, h))
        equal_pairs = sum(v*v for v in classes.values())
        full_overlap = n + 2*word.count(2)
        assert full_overlap >= equal_pairs
        squared = 4*n+2*sum(x*x for x in word)
        cost = 5*full_overlap+2*word.count(1)
        assert cost-squared == full_overlap
        assert g*squared >= 4*n*n
        assert (g*cost-4*n*n)*len(classes) >= g*n*n
        stats["strict_twins"] += int(full_overlap > equal_pairs)
        stats["corners"] += 1
    assert stats["strict_twins"] > 0
    return stats


def main():
    for t, size in ((2, 9), (3, 5), (3, 25), (4, 7), (4, 49), (5, 11), (5, 121)):
        print("Incidence sites, modulus, single matches", t, size, affine(t, size))
    print("Pair assignments", sum(pair_graph(m, 6) for m in range(2, 6)))
    print("Three-letter corners", dict(small_corners(5)))


if __name__ == "__main__":
    main()
