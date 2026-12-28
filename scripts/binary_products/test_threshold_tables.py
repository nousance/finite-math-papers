"""Tests Lemmas 18 to 20 and Proposition 21 of the paper on the tables of threshold graphs.

Usage: python3 test_threshold_tables.py M REPETITIONS SEED
The program takes every threshold graph on M vertices whose numbers of cliques and stable sets are an element
of F_M. For its sign table it chooses REPETITIONS times a random row and a random column as the two origins and
a random chain that ends at the first one.
It checks the graphs of the resulting triangle for both orders, those of the pair (A', B') at a random origin,
the numbers of cliques of each size, whether the pair is isolated, the exchange of A and B in the proof of
Proposition 22 and the points outside the hyperplane of the others. For an isolated pair in which the vertex 1
is not isolated it also goes through the second half of the proof of Proposition 21, for every apex rho of A':
the function h is given by an element of B, the first case, (23) for all t and t', the number of the differences
t - t', (24), the second triangle, built from a random chain of A' without rho, with the statements about its
graph, (25) and the conclusion. The arithmetic is exact. The program ends with an error if a statement fails.
"""

import random
import sys
from itertools import combinations, product

from binary_pairs import Span, cliques, complement, graph, is_threshold, isolated, maximal_pairs


def threshold_graph(word):
    """The threshold graph in which each letter adds an isolated vertex (I) or a universal one (U)."""
    return {frozenset((v, w)) for v, letter in enumerate(word) if letter == "U" for w in range(v)}


def affine_dimension(points):
    return Span([[x - y for x, y in zip(p, points[0])] for p in points[1:]]).dim()


def apexes(points):
    """The points outside the affine hull of the others."""
    return [p for p in points if (1, *p) not in Span([(1, *q) for q in points if q != p])]


def clique_sizes(vertices, edges):
    sizes = [len(c) for c in cliques(vertices, edges)]
    return tuple(sizes.count(k) for k in range(len(vertices) + 1))


def number_of_new_functions(points, m):
    """The numbers dim P_k - dim P_(k-1) of Lemma 19 (a) for k = 0, ..., m."""
    space, out = Span(), []
    for k in range(m + 1):
        before = space.dim()
        for s in combinations(range(m), k):
            space.add([int(all(p[j] for j in s)) for p in points])
        out.append(space.dim() - before)
    return tuple(out)


def pair_at(points, origin):
    """The pair at another point of A. A point is the tuple of its products with the elements of B.

    Elements of B that agree on all points are counted once.
    """
    moved = [tuple(x ^ o for x, o in zip(p, origin, strict=True)) for p in points]
    return list(zip(*dict.fromkeys(zip(*moved))))


def random_triangle(points, m, rng):
    """The values xi and eta for a triangle from a random chain that ends at the origin.

    Each cut is chosen at random among those that lower the affine dimension by one.
    """
    columns = range(len(points[0]))
    while True:
        current, cuts, outside = points, [], []
        while len(current) > 1:
            dimension = affine_dimension(current)
            for b in rng.sample(columns, len(columns)):
                zero = [p for p in current if not p[b]]
                if len(zero) < len(current) and affine_dimension(zero) == dimension - 1:
                    break
            else:
                break
            cuts.append(b)
            outside.append(rng.choice([p for p in current if p[b]]))
            current = zero
        if len(current) == 1:
            break
    assert len(cuts) == m and not any(current[0])
    return [tuple(p[b] for b in cuts) for p in points], [tuple(p[j] for p in outside) for j in columns], cuts


def random_chain(points, rng):
    """A random chain of a set of points of A, cut by functions y and 1 - y with y in B.

    The answer has the cuts, each of them an element of B and the value of y on the part that is kept, a random
    point that each cut removes, and the last point.
    """
    choices = [(b, bit) for b in range(len(points[0])) for bit in (0, 1)]
    for _ in range(1000):
        current, cuts, outside = points, [], []
        while len(current) > 1:
            dimension = affine_dimension(current)
            for b, bit in rng.sample(choices, len(choices)):
                kept = [p for p in current if p[b] == bit]
                if 0 < len(kept) < len(current) and affine_dimension(kept) == dimension - 1:
                    break
            else:
                break
            cuts.append((b, bit))
            outside.append(rng.choice([p for p in current if p[b] != bit]))
            current = kept
        if len(current) == 1:
            return cuts, outside, current[0]
    raise AssertionError("no chain found, against Lemma 20")


def check_equality(xi, eta, m):
    """Lemma 10 with equality and a threshold graph, for both orders. Returns the graphs of A and of B."""
    graphs = {}
    assert len(set(xi)) == len(xi) and len(set(eta)) == len(eta)
    for order in ("lex", "colex"):
        g, g_b = graph(xi, range(m), order, "A", m), graph(eta, range(m), order, "B", m)
        assert g_b == complement(range(m), g) and is_threshold(range(m), g), "Lemma 18"
        assert len(cliques(range(m), g)) == len(xi) and len(cliques(range(m), g_b)) == len(eta), "Lemma 18"
        graphs[order] = g, g_b
    return graphs


def check(word, rng, counts):
    m = len(word)
    whole = range(m)
    edges = threshold_graph(word)
    rows, columns = cliques(whole, edges), cliques(whole, complement(whole, edges))
    table = [tuple(len(k & i) for i in columns) for k in rows]
    j0 = rng.randrange(len(columns))  # this column becomes the zero element of B, by sign changes of rows
    table = [tuple(x ^ row[j0] for x in row) for row in table]
    a_set = pair_at(table, rng.choice(table))
    assert len(a_set[0]) == len(columns) and affine_dimension(a_set) == m
    xi, eta, cuts = random_triangle(a_set, m, rng)
    graphs = check_equality(xi, eta, m)  # Lemma 18 (a)
    g = graphs["lex"][0]
    if m > 1:
        smaller = [p for p in a_set if not p[cuts[0]]]
        check_equality(*random_triangle(pair_at(smaller, rng.choice(smaller)), m - 1, rng)[:2], m - 1)  # (b)

    # Lemma 19 and isolated pairs
    sizes = clique_sizes(whole, g)
    assert sizes == clique_sizes(whole, graphs["colex"][0]) == number_of_new_functions(xi, m), "Lemma 19 (a)"
    pair_is_isolated = bool(isolated(whole, g))
    assert pair_is_isolated == (m == 1 or sum((-1) ** k * c for k, c in enumerate(sizes)) < 0), "Lemma 19 (b)"
    swapped = graph([v[::-1] for v in eta], whole, "lex", "A", m)
    assert swapped == {frozenset(m - 1 - v for v in e) for e in graphs["colex"][1]}, "Proposition 22"
    assert m == 1 or bool(isolated(whole, swapped)) != pair_is_isolated, "Proposition 22"

    # Proposition 21 and Lemma 20
    tops = apexes(xi)
    assert bool(tops) == pair_is_isolated, "Proposition 21"
    for rho in tops:
        rest = [p for p in xi if p != rho]
        assert affine_dimension(rest) == m - 1, "Lemma 20"
        if any(rho):
            j = rho.index(1)
            parts = [[p for p in rest if not any(p[i] for i in range(s) if i != j)] for s in range(m + 1) if s != j]
            assert [affine_dimension(p) for p in parts] == list(range(m - 1, -1, -1)), "Lemma 20"
    counts["chains"] += 1
    if not pair_is_isolated or m == 1 or 0 in isolated(whole, g):
        return

    # The second half of the proof of Proposition 21. The vertices 1 and 2 of the paper are 0 and 1 here.
    products = dict(zip(xi, a_set, strict=True))  # the products of a point with all elements of B
    a_cut = [p for p in xi if p[0] == 0]
    removed = [p for p in xi if p[0] == 1]
    e = Span([[x - y for x, y in zip(p, removed[0])] for p in removed[1:]])
    for rho in apexes([p[1:] for p in a_cut]):
        rho = (0, *rho)
        # h_0 vanishes on E exactly if rho + E does not meet the affine hull of the other points
        others = Span([(1, *p) for p in a_cut if p != rho] + [(0, *row) for _, row in e.rows])
        without_rho = [products[p] for p in a_cut if p != rho]
        forms = [b for b, end in enumerate(products[rho]) if {p[b] for p in without_rho} == {1 - end}]
        assert forms, "h is in the set of the functions y and 1 - y for y in B'"
        b_h = rng.choice(forms)
        bit_h = without_rho[0][b_h]  # h is the function x -> <x, y> or its difference from 1, with y = B[b_h]
        high = [t for t in removed if products[t][b_h] != bit_h]
        low = [t for t in removed if products[t][b_h] == bit_h]
        assert ((1, *rho) in others) == bool(high and low)
        if (1, *rho) not in others:
            counts["zero"] += 1
            assert rho in tops, "Proposition 21, first case"
            continue
        counts["nonzero"] += 1
        difference = lambda p: [x - y for x, y in zip(p, rho)]
        coset = [p for p in a_cut if difference(p) in e]
        remaining = [p for p in a_cut if p not in coset]
        q = len(a_cut) - len(removed)

        # An exchange, and many points in one coset of E
        steps = {tuple(x - y for x, y in zip(t, s)) for t in high for s in low}
        for step in steps:
            moved = tuple(x - y for x, y in zip(rho, step))
            assert moved in a_cut and moved != rho, "(23)"
        assert len(steps) >= len(high) + len(low) - 1, "the number of differences"
        counts["exchanges"] += len(high) * len(low)
        assert len(coset) >= len(removed), "(24)"

        # Another triangle: the first cut is the old one, the second is h, the others are a chain of A' without rho
        chain, outside, end = random_chain(without_rho, rng)
        assert len(chain) == m - 2 and end[cuts[0]] == 0, "Lemma 20"
        chain = [(cuts[0], 0), (b_h, bit_h), *chain]
        outside = [products[rng.choice(removed)], products[rho], *outside]
        new_xi = [tuple(p[b] ^ bit for b, bit in chain) for p in a_set]
        new_eta = [tuple(p[j] ^ end[j] for p in outside) for j in range(len(end))]
        new_g = check_equality(new_xi, new_eta, m)["lex"][0]
        alone = isolated(whole, new_g)
        neighbours = [v for v in whole if frozenset((0, v)) in new_g]
        assert 1 in neighbours, "the vertices 1 and 2 are adjacent"
        assert all(0 in edge for edge in new_g if 1 in edge), "the vertex 2 has no neighbour in G - 1"
        assert sorted(alone + neighbours) == list(whole)[1:], "the vertex 1 is universal in G_0"
        assert len(alone) == q and len(neighbours) == e.dim() == m - 1 - q, "(25)"
        assert len(remaining) == q >= 1, "Proposition 21, conclusion"
        assert Span([row for _, row in e.rows] + [difference(p) for p in remaining]).dim() == m - 1
        assert all(p in tops for p in remaining), "Proposition 21, conclusion"


def main():
    m, repetitions, seed = (int(x) for x in sys.argv[1:4])
    rng = random.Random(seed)
    front, seen, counts = maximal_pairs(m), 0, dict(chains=0, zero=0, nonzero=0, exchanges=0)
    for word in product("IU", repeat=m - 1):
        word = ("I", *word)  # the first letter has no effect
        edges = threshold_graph(word)
        if (len(cliques(range(m), edges)), len(cliques(range(m), complement(range(m), edges)))) in front:
            seen += 1
            for _ in range(repetitions):
                check(word, rng, counts)
    print(f"m={m}: {seen} threshold graphs with a pair in F_{m}, {counts['chains']} chains, no failure. "
          f"In the proof of Proposition 21 h_0 is zero on E {counts['zero']} times and not {counts['nonzero']} times, "
          f"with {counts['exchanges']} exchanges (23)")


main()
