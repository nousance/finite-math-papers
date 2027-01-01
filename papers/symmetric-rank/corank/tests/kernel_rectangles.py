"""Finite controls for deleting, copying and conditioning on rank rectangles.

These check identities, not asymptotic estimates. All ranks use elimination
without division. For the Gaussian integer tests there are at most four
pivots and entries initially have magnitude at most one. Three updates
bounded by 2M² keep every intermediate an exactly representable integer
in both components.
"""
from collections import Counter
from itertools import combinations, product
from math import comb, prod

from .switching import rank


def restriction(a, rows, cols):
    return rank([[a[i][j] for j in cols] for i in rows], None)


def full(a, rows, cols, h):
    return all(restriction(a, rows, cols-{i}) == h for i in cols)


def compare(n, weights):
    vertices = set(range(n))
    pairs = list(combinations(sorted(vertices), 2))
    stats = Counter()
    event_weights = Counter()
    total_weight = sum(weights.values())
    for word in product(weights, repeat=len(pairs)):
        a = [[0]*n for _ in range(n)]
        for (i, j), x in zip(pairs, word, strict=True):
            a[i][j] = a[j][i] = x
        stats["matrices"] += 1
        weight = prod(weights[x] for x in word)
        dim = rank(a, None)
        active = {i for i in vertices if restriction(a, vertices, vertices-{i}) == dim}
        exact = []
        for s in range(1, n+1):
            for indices in combinations(sorted(vertices), s):
                J = set(indices)
                h = restriction(a, vertices, J)
                if h == s or not full(a, vertices, J, h):
                    continue
                d = s-h
                stats["rectangles"] += 1
                event_weights[d, indices] += weight
                assert J <= active and d <= n-dim
                if d == n-dim:
                    exact.append(J)

                exterior = vertices-J
                releases = 0
                for z in J:
                    smaller = J-{z}
                    if not full(a, vertices, smaller, h):
                        continue
                    releases += 1
                    assert restriction(a, exterior, smaller) == restriction(a, exterior, J)
                    if restriction(a, vertices-{z}, J) != h:
                        continue
                    # Projecting away row z before removing its column
                    # must still leave the full smaller support.
                    assert restriction(a, vertices-{z}, smaller) == h
                    assert full(a, vertices-{z}, smaller, h)
                    for i in exterior:
                        # Any old exterior word can be copied onto the reduced set.
                        b = [r[:] for r in a]
                        for j in smaller:
                            b[z][j] = b[j][z] = a[i][j]
                        assert restriction(b, vertices, smaller) == h
                        assert full(b, vertices, smaller, h)
                        stats["redirects"] += 1
                assert releases >= s-2*h
                stats["releases"] += releases

                good = 0
                for z in exterior:
                    if restriction(a, vertices-{z}, J) != h:
                        continue
                    good += 1
                    assert full(a, vertices-{z}, J, h)
                    for i in J:
                        ix = [i if j == z else j for j in range(n)]
                        b = [[a[j][k] for k in ix] for j in ix]
                        assert b[z] == b[i] and b[z][i] == 0
                        assert restriction(b, vertices, J | {z}) == h
                        assert full(b, vertices, J | {z}, h)
                        stats["copies"] += 1
                assert good >= n-s-h
        assert exact == ([active] if n-dim else [])

    for (d, cols), observed in event_weights.items():
        first = tuple(range(len(cols)))
        assert event_weights[d, first] == observed
    for s in range(1, n+1):
        tallies = sum_over_rectangles(n, s, weights)
        for d in range(1, s+1):
            assert event_weights[d, tuple(range(s))] == (
                total_weight**comb(n-s, 2) * tallies[d]
            )
            stats["mass_checks"] += 1
    return stats


def sum_over_rectangles(n, s, weights):
    """Independently expose the corner and the outside rows on one support."""
    pairs = list(combinations(range(s), 2))
    tallies = Counter()
    for inside in product(weights, repeat=len(pairs)):
        b = [[0]*s for _ in range(s)]
        for (i, j), z in zip(pairs, inside, strict=True):
            b[i][j] = b[j][i] = z
        mass = prod(weights[z] for z in inside)
        for outside in product(weights, repeat=s*(n-s)):
            rows = b + [outside[i:i+s] for i in range(0, len(outside), s)]
            h = rank(rows, None)
            # The row space must not contain any coordinate vector.
            if h == s or any(
                rank(rows + [[int(j == i) for j in range(s)]], None) == h
                for i in range(s)
            ):
                continue
            tallies[s-h] += mass * prod(weights[z] for z in outside)
    return tallies


def main():
    print("Real", dict(compare(4, {0: 1, 1: 3, 2: 2})))
    print("Complex", dict(compare(4, {0: 2, 1: 4, 1j: 3, -1: 4})))


if __name__ == "__main__":
    main()
