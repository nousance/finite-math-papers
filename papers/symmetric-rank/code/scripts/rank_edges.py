"""Deterministic graph family of Paper 11, prescribed counts, Section 3.

Each index selects a different graph. The bound is for one fixed placement of
the multipartite background. Zero choices say nothing about other placements.
"""

from argparse import ArgumentParser
from itertools import combinations, product
from math import comb

from entry_counts import core_edges, plan
from principal_blocks import independent_rows


def dimensions(s):
    """Return the number of ordinary positions and the required ones."""
    a = s.active
    if s.w not in (0, 1) or (not s.w and not s.hubs):
        raise ValueError("use one private leaf, or the incident construction without it")
    if a < (1 if s.hubs and s.w else 3):
        raise ValueError("not enough active vertices to place the pairs")
    return s.free + s.w*(s.n-2) - 2*a, s.edges - s.forced - s.w - a


def count(s):
    total, ones = dimensions(s)
    return comb(total, ones) if 0 <= ones <= total else 0


def unrank(total, ones, index):
    """Bits of given weight in lexicographic order, zero-based."""
    if not 0 <= ones <= total or not 0 <= index < comb(total, ones):
        raise ValueError("invalid weight or graph index")
    size = comb(total, ones)
    for remaining in range(total, 0, -1):
        without = size * (remaining-ones) // remaining
        if index < without:
            yield 0
            size = without
        else:
            yield 1
            index -= without
            ones -= 1
            size -= without


def _set(x, pair, value):
    i, j = pair
    x[i][j] = x[j][i] = value


def _incident(s):
    """Inactive representatives and extra vertices, one extra per active row."""
    j = s.active
    extras = []
    for size in s.parts:
        extras.extend((j, i) for i in range(j+1, j+size))
        j += size
    return extras[:s.active]


def _cycle(a):
    return [(i, i+1) for i in range(a-1)] + [(0, a-1)]


def _fill_incident(x, extras):
    """Successive leading minors are affine with nonzero slope in the next bit."""
    for i, (_, j) in enumerate(extras):
        rows = ([x[k][e] - x[k][r] for r, e in extras[:i+1]] for k in range(i+1))
        if len(independent_rows(rows)) < i+1:
            _set(x, (i, j), 1)


def _fill_cycle(x, s, cycle):
    """Keep each successive off-diagonal minor nonzero, then close the cycle."""
    a = s.active
    h = len(s.parts)

    def entry(i, j):
        # Schur complement times h-1.
        return (h-1)*x[i][j] - h*(i < s.joined and j < s.joined)

    for r, edge in enumerate(cycle[:-2], start=1):
        minor = ([entry(i, j) for j in range(1, r+1)] for i in range(r))
        if len(independent_rows(minor)) < r:
            _set(x, edge, 1)
    for u, v in product(range(2), repeat=2):
        _set(x, cycle[-2], u)
        _set(x, cycle[-1], v)
        if len(independent_rows([entry(i, j) for j in range(a)] for i in range(a))) == a:
            return
    raise AssertionError("the last mixed difference must be nonzero")


def graph(s, index):
    """Construct one labelled graph from a plan and an index smaller than count(s)."""
    total, ones = dimensions(s)
    if not 0 <= index < count(s):
        raise ValueError("graph index outside this family")
    x = [bytearray(s.n) for _ in range(s.n)]
    fixed, free = core_edges(s)
    for edge in fixed:
        _set(x, edge, 1)
    if s.hubs:
        extras = _incident(s)
        pivots = [(i, j) for i, (_, j) in enumerate(extras)]
    else:
        pivots = _cycle(s.active)
    if s.w:
        _set(x, (s.n-2, s.n-1), 1)
        spokes = [(i, s.n-2) for i in range(s.n-2)]
        free.extend(spokes)
        partners = spokes[:s.active]
    else:
        partners = list(combinations(range(s.active), 2))[:s.active]
    omitted = set(pivots + partners)
    ordinary = (e for e in free if e not in omitted)
    for edge, bit in zip(ordinary, unrank(total, ones, index), strict=True):
        _set(x, edge, bit)
    if s.hubs:
        _fill_incident(x, extras)
    else:
        _fill_cycle(x, s, pivots)
    for (i, j), partner in zip(pivots, partners, strict=True):
        _set(x, partner, 1-x[i][j])
    return tuple(map(bytes, x))


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("t", type=int)
    parser.add_argument("m", type=int)
    parser.add_argument("--parts", type=int, required=True)
    parser.add_argument("--incident", action="store_true", help="all edges meeting the active set")
    parser.add_argument("--no-leaf", action="store_true", help="pair inside the active set (incident only)")
    parser.add_argument("--index", type=int, help="also print this graph, starting at zero")
    args = parser.parse_args()
    try:
        s = plan(args.n, args.t, args.m, int(not args.no_leaf), hubs=args.incident, h=args.parts)
        total, ones = dimensions(s)
        number = count(s)
        print(f"parts {s.parts}, active {s.active}, fixed joins {s.joined}")
        if not number:
            parser.error("no graph from this placement")
        print(f"binom({total}, {ones}) >= 2^{number.bit_length()-1} distinct graphs")
        if args.index is not None:
            x = graph(s, args.index)
            if len(independent_rows(x)) != args.t or sum(map(sum, x)) != 2*args.m:
                raise ArithmeticError("failed rank or edge check")
            for row in x:
                print("".join(map(str, row)))
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
