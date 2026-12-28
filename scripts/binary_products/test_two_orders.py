"""Tests Lemma 10, Proposition 12, Lemmas 15 to 17 and Proposition 22 of the paper on random binary pairs.

Usage: python3 test_two_orders.py TRIALS SEED
For each m from 1 to 7 the program draws TRIALS binary pairs (A, B) in R^m with a triangle. A point x is
written with the coordinates <x, y_1>, ..., <x, y_m>. So A is a set of zero-one vectors, y_j is the j-th
unit form, and (12) says that x_i has zeros before the i-th coordinate and a one there.
Lemma 10, Proposition 12, (22) and Lemma 15 are checked for every pair. Lemmas 16 and 17 are checked for the
tight pairs, that is, those with equality in both bounds of Lemma 10 for the lexicographic order. Proposition 22
is checked for the pairs whose sizes are an element of F_m. The program prints the numbers of these pairs, and
how many different elements of F_m occur. The arithmetic is exact. The program ends with an error if a
statement fails.
"""

import random
import sys
from itertools import product

from binary_pairs import Span, cliques, complement, graph, lies_below, maximal_pairs, without


def value(form, point):
    return sum(c * x for c, x in zip(form, point, strict=True))


def forms_from_values(triangle):
    """All forms with values 0 and 1 at x_1, ..., x_m."""
    m = len(triangle)
    for values in product((0, 1), repeat=m):
        form = [0] * m
        for i in reversed(range(m)):
            form[i] = values[i] - sum(triangle[i][j] * form[j] for j in range(i + 1, m))
        yield tuple(form)


def random_pair(m, rng):
    zero = (0,) * m
    units = {tuple(int(i == j) for j in range(m)) for i in range(m)} | {zero}
    triangle = [(0,) * i + (1,) + tuple(rng.randint(0, 1) for _ in range(m - i - 1)) for i in range(m)]
    points = {zero, *triangle}
    forms = list(forms_from_values(triangle))
    others = [p for p in product((0, 1), repeat=m) if p not in points]
    rng.shuffle(others)
    if rng.random() < 0.5:  # some points, then all forms that fit
        points.update(others[:rng.randint(0, len(others))])
    else:                   # a few forms, then all points that fit, then all forms that fit
        kept = units | set(rng.sample(forms, rng.randint(0, min(6, len(forms)))))
        points.update(p for p in others if all(value(c, p) in (0, 1) for c in kept))
    fitting = {c for c in forms if all(value(c, p) in (0, 1) for p in points)}
    assert units <= fitting
    if rng.random() < 0.5:  # B need not be as large as possible
        share = rng.random()
        fitting = units | {c for c in fitting if rng.random() < share}
    return sorted(points), sorted(fitting), triangle


def threshold_word(table):
    """The steps of a threshold graph with this sign table, up to permutations and sign changes, or None.

    The letter I stands for an isolated vertex, which gives (26), and U for a universal one, which gives the
    transpose. The table is reduced: no two rows and no two columns agree up to sign.
    """
    if len(table) == len(table[0]) == 1:
        return ""
    for letter, rows in (("I", table), ("U", list(zip(*table)))):
        for i, last in enumerate(rows):
            classes = {}
            for column, end in zip(zip(*rows[:i], *rows[i + 1:]), last):
                sign = column[0] if column else 1
                classes.setdefault(tuple(sign * x for x in column), []).append(sign * end)
            if all(sorted(ends) == [-1, 1] for ends in classes.values()):
                smaller = list(zip(*classes))
                word = threshold_word(smaller if letter == "I" else list(zip(*smaller)))
                return None if word is None else word + letter
    return None


def sizes_of(word):
    a, b = 1, 1
    for letter in word:
        a, b = (a + 1, 2 * b) if letter == "I" else (2 * a, b + 1)
    return a, b


def check(m, rng, front, counts):
    points, forms, triangle = random_pair(m, rng)
    xi = points
    eta = [tuple(value(c, x) for x in triangle) for c in forms]
    sizes, whole, rest = (len(points), len(forms)), range(m), range(1, m)
    graphs = {}
    for order in ("lex", "colex"):
        graphs[order] = graph(xi, whole, order, "A", m)
        assert not graphs[order] & graph(eta, whole, order, "B", m), "Lemma 10"
        bounds = (len(cliques(whole, graphs[order])), len(cliques(whole, complement(whole, graphs[order]))))
        assert lies_below(sizes, {bounds}), "Lemma 10"
    assert lies_below(sizes, front), "Proposition 12"

    # The first cut, with the lexicographic order. The vertex 1 of the paper is 0 here.
    g = graphs["lex"]
    a_cut = [p for p in points if p[0] == 0]
    removed = [p for p in points if p[0] == 1]
    g_cut = graph(a_cut, rest, "lex", "A", m)
    differences = [[x - y for x, y in zip(p, removed[0], strict=True)] for p in removed[1:]]
    space, n = Span(), []
    for l in rest:
        if differences and space.add([d[l] for d in differences]):
            n.append(l)
    n_bar = [l for l in rest if l not in n]
    restrictions = [c[1:] for c in forms]
    b_cut = set(restrictions)
    doubles = [c for c in b_cut if restrictions.count(c) == 2]
    assert len(forms) == len(b_cut) + len(doubles), "(22)"
    assert g_cut <= without(0, g) and all(frozenset((0, l)) in g for l in n), "Lemma 15 (a)"
    assert len(removed) <= len(cliques(n, g)), "Lemma 15 (b)"
    assert len(doubles) <= len(cliques(n_bar, complement(rest, g_cut))), "Lemma 15 (c)"

    counts["pairs"] += 1
    if sizes in front:
        counts["maximal"] += 1
        counts["elements"].add(sizes)
        word = threshold_word([[1 - 2 * value(c, p) for c in forms] for p in points])
        assert word is not None and len(word) == m and sizes_of(word) == sizes, "Proposition 22"
    if sizes != (len(cliques(whole, g)), len(cliques(whole, complement(whole, g)))):
        return
    counts["tight"] += 1
    assert n == [l for l in rest if frozenset((0, l)) in g], "Lemma 16"
    assert len(removed) == len(cliques(n, g)) and g_cut == without(0, g), "Lemma 16"
    assert len(a_cut) == len(cliques(rest, g_cut)), "Lemma 16"
    assert len(b_cut) == len(cliques(rest, complement(rest, g_cut))), "Lemma 16"
    all_forms = {c for c in forms_from_values(triangle) if all(value(c, p) in (0, 1) for p in points)}
    assert all_forms == set(forms), "Lemma 17 (a)"
    all_points = {p for p in product((0, 1), repeat=m) if all(value(c, p) in (0, 1) for c in forms)}
    assert all_points == set(points), "Lemma 17 (b)"


def main():
    trials, seed = int(sys.argv[1]), int(sys.argv[2])
    rng = random.Random(seed)
    for m in range(1, 8):
        front, counts = maximal_pairs(m), dict(pairs=0, tight=0, maximal=0, elements=set())
        for _ in range(trials):
            check(m, rng, front, counts)
        print(f"m={m}: {counts['pairs']} binary pairs with a triangle, {counts['tight']} of them tight, "
              f"{counts['maximal']} with sizes in F_{m} ({len(counts['elements'])} of its {len(front)} elements), "
              f"no failure", flush=True)


main()
