"""Count the cliques of the graphs in Appendix B of the paper on clique counts.

A graph is a list of integers. Bit w of the entry for v says that the vertices v and
w are not adjacent. The two counting routines read only this list. They know nothing
of the construction. The program stops with an error if a count is wrong.
"""

from random import Random


def with_core(m, missing, pairs):
    """A clique on the vertices 0, ..., m - 1 and one more vertex for each set in
    the list `missing`, which contains the core vertices that it is not adjacent to.
    The further vertices i and j are not adjacent if (i, j) is in `pairs`."""
    graph = [0] * (m + len(missing))
    edges = [(c, m + i) for i, N in enumerate(missing) for c in N]
    for v, w in edges + [(m + i, m + j) for i, j in pairs]:
        graph[v] |= 1 << w
        graph[w] |= 1 << v
    return graph


def shuffled(graph, random):
    """The same graph with its vertices in a random order."""
    order = list(range(len(graph)))
    random.shuffle(order)
    new = [0] * len(graph)
    for v, missing in enumerate(graph):
        new[order[v]] = sum(1 << order[w] for w in range(len(graph)) if missing >> w & 1)
    return new


def cliques_over_all_sets(graph):
    """Go through all sets of vertices. The set S is a clique if S without its
    first vertex v is one and contains only vertices adjacent to v."""
    clique = bytearray(1 << len(graph))
    clique[0] = 1
    for S in range(1, len(clique)):
        rest = S & S - 1
        clique[S] = clique[rest] and not graph[(S ^ rest).bit_length() - 1] & rest
    return sum(clique)


def cliques_by_branching(graph, vertices=None):
    """Count the cliques without and with a vertex v that has as many vertices not
    adjacent to it as possible. If there is no such pair, every set is a clique."""
    if vertices is None:
        vertices = (1 << len(graph)) - 1
    degrees = ((graph[v] & vertices).bit_count() for v in range(len(graph)) if vertices >> v & 1)
    if not any(degrees):
        return 1 << vertices.bit_count()
    v = max((v for v in range(len(graph)) if vertices >> v & 1), key=lambda v: (graph[v] & vertices).bit_count())
    rest = vertices & ~(1 << v)
    return cliques_by_branching(graph, rest) + cliques_by_branching(graph, rest & ~graph[v])


def main():
    random = Random(1)
    # The two graphs of section B.4. The core vertices are 1, ..., m in the paper.
    # The vertex p_1 is not adjacent to p_2 and p_3.
    for m, k, missing in (
        (11, 3821, [{1}, {2, 3}, {1, 4, 5, 6}, {1, 7, 8, 9, 10, 11}]),
        (12, 8983, [{1}, {1, 2, 3}, set(range(4, 12)), {1, 12}]),
    ):
        graph = with_core(m, [{c - 1 for c in N} for N in missing], [(0, 1), (0, 2)])
        assert cliques_over_all_sets(graph) == cliques_by_branching(shuffled(graph, random)) == k
        # One more vertex, adjacent to all others.
        assert cliques_by_branching([*graph, 0]) == 2 * k
        print(f"graph on {m + 4} vertices: {k} cliques, counted over all sets of vertices")

    # The graph in the proof of Theorem B.4, for the numbers of Corollary B.5.
    a1, a2, a3, a4 = 167, 140, 113, 86
    for n in 1066, 1067, 1500:
        m = n - 3
        core, Y, X = set(range(m)), set(range(a2)), set(range(a2, a2 + a1))
        X2 = set(range(a4)) | set(range(a2, a2 + a3 - a4))
        graph = shuffled(with_core(m, [core - X, core - Y, core - X2], [(0, 2)]), random)
        k = 2**m + 2**a1 + 2**a2 + 2**a3 + 2**a4 + 1
        assert cliques_by_branching(graph) == k and 2 ** (n - 3) < k < 2 ** (n - 2)
        print(f"graph on {n} vertices: 2^{m} + 2^{a1} + 2^{a2} + 2^{a3} + 2^{a4} + 1 cliques")
    print("all counts agree")


if __name__ == "__main__":
    main()
