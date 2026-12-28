"""Common parts of the programs for Sections 12 and 13 of the paper.

Exact linear algebra over the rational numbers, the standard sets of Section 12.2 for the two orders,
cliques of small graphs and the sets F_m of maximal pairs of Theorem D. The indices 1, ..., m of the paper
are 0, ..., m-1 here. A set of edges is a set of frozensets with two elements.
"""

from itertools import combinations
from math import gcd


class Span:
    """The space spanned by some integer vectors, kept as an echelon basis of integer vectors."""

    def __init__(self, vectors=()):
        self.rows = []
        for v in vectors:
            self.add(v)

    def reduce(self, vector):
        """A multiple of the vector plus an element of the space, zero exactly if the vector is in it."""
        v = list(vector)
        for pivot, row in self.rows:
            if v[pivot]:
                a, b = row[pivot], v[pivot]
                v = [a * x - b * y for x, y in zip(v, row, strict=True)]
        g = gcd(*v)
        return [x // g for x in v] if g > 1 else v

    def add(self, vector):
        """Adds the vector. The answer says whether the dimension increased."""
        v = self.reduce(vector)
        for i, x in enumerate(v):
            if x:
                self.rows.append((i, v))
                return True
        return False

    def __contains__(self, vector):
        return not any(self.reduce(vector))

    def dim(self):
        return len(self.rows)


def order_key(order, side, m):
    """Sorts sets by size, then in the order "lex" or "colex" for side "A" and in its reverse for "B"."""
    def key(s):
        word = [int(j in s) for j in range(m)]
        if order == "colex":
            word.reverse()
        first_with_one = (order == "lex") == (side == "A")
        return len(s), [-x if first_with_one else x for x in word]
    return key


def standard_sets(values, index, order, side, m):
    """The standard sets, among the subsets of index, for points given by the values of m functions."""
    subsets = [frozenset(c) for k in range(len(index) + 1) for c in combinations(index, k)]
    space, out = Span(), []
    for s in sorted(subsets, key=order_key(order, side, m)):
        if space.dim() == len(values):
            break
        if space.add([int(all(v[j] for j in s)) for v in values]):
            out.append(s)
    assert len(out) == len(values), "Lemma 9 (a)"
    return out


def graph(values, index, order, side, m):
    """The edges of the graph of Section 12.2: the standard sets with two elements."""
    return {s for s in standard_sets(values, index, order, side, m) if len(s) == 2}


def cliques(vertices, edges):
    vertices = list(vertices)
    return [frozenset(c) for k in range(len(vertices) + 1) for c in combinations(vertices, k)
            if all(frozenset(p) in edges for p in combinations(c, 2))]


def complement(vertices, edges):
    return {frozenset(p) for p in combinations(vertices, 2)} - edges


def without(vertex, edges):
    return {e for e in edges if vertex not in e}


def isolated(vertices, edges):
    return [v for v in vertices if not any(v in e for e in edges)]


def is_threshold(vertices, edges):
    vertices = set(vertices)
    while vertices:
        for v in vertices:
            if sum(frozenset((v, w)) in edges for w in vertices if w != v) in (0, len(vertices) - 1):
                vertices.remove(v)
                break
        else:
            return False
    return True


def maximal(pairs):
    """The maximal ones among some pairs. From the largest a downwards, a pair is maximal if its b is a record."""
    out, record = set(), 0
    for a, b in sorted(pairs, reverse=True):
        if b > record:
            out.add((a, b))
            record = b
    return out


def maximal_pairs(m):
    """The set F_m of Theorem D."""
    pairs = {(1, 1)}
    for _ in range(m):
        pairs = maximal({(2 * a, b + 1) for a, b in pairs} | {(a + 1, 2 * b) for a, b in pairs})
    return pairs


def lies_below(pair, pairs):
    return any(pair[0] <= a and pair[1] <= b for a, b in pairs)
