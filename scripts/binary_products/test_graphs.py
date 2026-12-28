"""Tests Lemma 11 and Corollary 13 of the paper.

Usage: python3 test_graphs.py N M
The program makes every graph with at most N vertices, one of each isomorphism type, and compares the numbers of
types with the known ones, for N up to 7. For each graph G it checks that (c(G), i(G)) lies below F_m, and that
G is a threshold graph if the pair is an element of F_m. For each ordered pair of vertices u, w it makes the
compression in the proof of Lemma 11, compares both changes with (17), and checks that one of the numbers
increases if P and Q are not empty. It checks that a graph is nested if and only if it is a threshold graph, and
that each element of F_m occurs.
For all m up to M it checks that every element of F_m satisfies both bounds of Corollary 13 for d = m + 1, and
that the pairs in its last statement are elements of F_m. The arithmetic is exact. The program ends with an
error if a check fails.

A graph is the tuple of the neighbourhoods of its vertices 0, ..., m-1, and a set of vertices is a bit mask.
"""

import sys
from itertools import permutations, product

from binary_pairs import lies_below, maximal_pairs

TYPES = (1, 1, 2, 4, 11, 34, 156, 1044)  # numbers of graphs with 0, ..., 7 vertices up to isomorphism


def bits(mask):
    return [v for v in range(mask.bit_length()) if mask >> v & 1]


def complement(g):
    full = (1 << len(g)) - 1
    return tuple(full & ~row & ~(1 << v) for v, row in enumerate(g))


def cliques(g, inside):
    """The number of cliques of the graph that are contained in a set of vertices."""
    if not inside:
        return 1
    v = inside.bit_length() - 1
    rest = inside & ~(1 << v)
    return cliques(g, rest) + cliques(g, rest & g[v])


def standard_form(g):
    """The same tuple for isomorphic graphs: the least one among some numberings of the vertices.

    The vertices are first sorted by data that an isomorphism preserves, and only vertices with the same data
    are permuted.
    """
    def data(v):
        near = bits(g[v])
        return len(near), sorted(len(bits(g[w])) for w in near), sum(len(bits(g[v] & g[w])) for w in near)

    groups = {}
    for v in range(len(g)):
        groups.setdefault(repr(data(v)), []).append(v)
    best = None
    for parts in product(*(permutations(groups[key]) for key in sorted(groups))):
        order = [v for part in parts for v in part]
        place = {v: k for k, v in enumerate(order)}
        new = tuple(sum(1 << place[w] for w in bits(g[v])) for v in order)
        if best is None or new < best:
            best = new
    return best


def graphs(n):
    """One graph of each isomorphism type for each number of vertices up to n."""
    level = [()]
    yield level
    for m in range(n):
        level = {standard_form((*(row | (near >> v & 1) << m for v, row in enumerate(g)), near))
                 for g in level for near in range(1 << m)}
        yield sorted(level)


def is_threshold(g):
    left = (1 << len(g)) - 1
    while left:
        for v in bits(left):
            if g[v] & left in (0, left & ~(1 << v)):
                left &= ~(1 << v)
                break
        else:
            return False
    return True


def check_compression(g, u, w):
    """(17) for the compression that moves the edges from u to P over to w. Says if P or Q is empty."""
    m = len(g)
    full, pair = (1 << m) - 1, 1 << u | 1 << w
    p, q, c = g[u] & ~g[w] & ~pair, g[w] & ~g[u] & ~pair, g[u] & g[w]
    new = list(g)
    for v in bits(p):
        new[u] ^= 1 << v
        new[w] ^= 1 << v
        new[v] ^= pair

    def meeting_both(graph, inside):
        return (cliques(graph, inside) - cliques(graph, inside & ~p) - cliques(graph, inside & ~q)
                + cliques(graph, inside & ~p & ~q))

    stable = cliques(complement(new), full) - cliques(complement(g), full)
    clique = cliques(new, full) - cliques(g, full)
    assert stable == meeting_both(complement(g), full & ~pair & ~c), "(17), stable sets"
    assert clique == meeting_both(g, c | p | q), "(17), cliques"
    assert stable >= 0 and clique >= 0 and (stable + clique > 0 or not p or not q), "the end of the process"
    return not p or not q


def check_graphs(n):
    types = compressions = 0
    for m, level in enumerate(graphs(n)):
        assert m >= len(TYPES) or len(level) == TYPES[m], "the number of graphs"
        front, attained = maximal_pairs(m), set()
        for g in level:
            full = (1 << m) - 1
            sizes = cliques(g, full), cliques(complement(g), full)
            assert lies_below(sizes, front), "Lemma 11"
            if sizes in front:
                attained.add(sizes)
                assert is_threshold(g), "Lemma 11, the case of equality"
            nested = all([check_compression(g, u, w) for u, w in permutations(range(m), 2)])
            assert nested == is_threshold(g), "nested graphs are threshold graphs"
            compressions += m * (m - 1)
        assert attained == front, "each element occurs"
        types += len(level)
    print(f"Lemma 11: {types} graphs with at most {n} vertices, {compressions} compressions, no failure")


def check_bounds(m_max):
    elements = 0
    for m in range(1, m_max + 1):
        front, d = maximal_pairs(m), m + 1
        for a, b in front:
            for x, y in ((a, b), (b, a)):
                # 2x <= 2^(d-1) + 2^(2d-1-y), without fractions and without huge numbers
                excess = x - 2 ** (m - 1)
                assert excess <= 0 or (y <= 2 * m and excess * 2 ** y <= 2 ** (2 * m)), "Corollary 13"
        for j in range(d - 1):
            assert (2 ** (d - 2) + 2 ** (d - 2 - j), d + j) in front, "Corollary 13, the last statement"
        elements += len(front)
    print(f"Corollary 13: {elements} elements of F_m for m from 1 to {m_max}, no failure")


def main():
    n, m_max = int(sys.argv[1]), int(sys.argv[2])
    check_graphs(n)
    check_bounds(m_max)


main()
