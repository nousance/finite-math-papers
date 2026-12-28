"""Check the example of dimension nine in the paper on cube sections.

The first part counts the points of both sections directly. The second part looks
for a graph on nine vertices with 127 cliques. If C is a largest clique and Q the
set of the other q vertices, then 127 <= 2^9 (3/4)^q gives q <= 4, and the seven
ones in the binary expansion of 127 need at least seven terms, so q >= 3.
"""

from itertools import combinations, combinations_with_replacement, product


def hyperplane_points():
    """The ten coordinates of Proposition 10.1."""
    return sum(
        sum(x) == 2 * (y + z)
        for *x, y, z in product((0, 1), repeat=10)
    )


def section_points():
    """The earlier sixteen-coordinate example."""
    total = 0
    for a, b, c, d, *y in product((0, 1), repeat=9):
        u, v = c - a, d - b
        outputs = (a + b, y[0] + u, y[1] + v, y[2] + v, y[3] + v, y[4] + u, y[4] + v)
        total += all(t in (0, 1) for t in outputs)
    return total


def clique_counts(n, q):
    """All clique counts of graphs on n vertices in which some n - q form a clique."""
    subsets = range(1 << q)
    # Each vertex of the clique C is described by the set of vertices of Q it misses.
    exponents = {
        tuple(sum(not (s & m) for m in missed) for s in subsets)
        for missed in combinations_with_replacement(subsets, n - q)
    }
    pairs = list(combinations(range(q), 2))
    cliques = set()
    for chosen in product((0, 1), repeat=len(pairs)):
        absent = [(1 << i) | (1 << j) for (i, j), e in zip(pairs, chosen) if not e]
        cliques.add(tuple(s for s in subsets if all(s & p != p for p in absent)))
    return {sum(1 << b[s] for s in family) for family in cliques for b in exponents}


if __name__ == "__main__":
    points = hyperplane_points()
    assert points == section_points() == 127
    print("points of each section in dimension nine", points)
    for q in (3, 4):
        assert points not in clique_counts(9, q)
        print(f"no graph on nine vertices with {9 - q} vertices forming a clique has {points} cliques")
