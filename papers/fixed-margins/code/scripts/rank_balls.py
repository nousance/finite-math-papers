"""Exact neighborhoods and largest packings of small square regular tables."""

import argparse
from collections import Counter
from fractions import Fraction
from itertools import combinations, product


def tables(n, d):
    """Enumerate labelled binary tables of order n with every line sum d."""
    if not (3 <= n <= 5 and 0 < d < n and (n < 5 or d in (1, 4))):
        raise ValueError("use n = 3 or 4 with 0 < d < n, or n = 5 with d = 1 or 4")
    rows = [tuple(int(j in ones) for j in range(n)) for ones in combinations(range(n), d)]
    return [x for x in product(rows, repeat=n) if all(sum(col) == d for col in zip(*x))]


def difference_rank(x, y):
    """Real rank of x - y by integer elimination without division."""
    basis = {}
    for a, b in zip(x, y):
        row = [u - v for u, v in zip(a, b)]
        for j in range(len(row)):
            if not row[j]:
                continue
            if j not in basis:
                basis[j] = row
                break
            pivot = basis[j]
            row = [pivot[j]*u - row[j]*v for u, v in zip(row, pivot)]
    return len(basis)


def graphs(space, r):
    """An edge joins two tables allowed in the same packing. Store neighbors as bits."""
    if not 1 <= r <= len(space[0]) - 2:
        raise ValueError("require 1 <= r <= n - 2")
    h = r + 1
    edges = {rule: [0] * len(space) for rule in ("rows", "either", "rank")}
    columns = [tuple(zip(*x)) for x in space]
    for i, j in combinations(range(len(space)), 2):
        dr = sum(a != b for a, b in zip(space[i], space[j]))
        dc = sum(a != b for a, b in zip(columns[i], columns[j]))
        # A difference on h rows or h columns has rank at most h-1.
        allowed = {
            "rows": dr > h,
            "either": min(dr, dc) > h,
            "rank": difference_rank(space[i], space[j]) > r,
        }
        for rule, ok in allowed.items():
            if ok:
                edges[rule][i] |= 1 << j
                edges[rule][j] |= 1 << i
    return edges


def largest_packing(edges):
    """Find a maximum clique by branching on vertices and pruning by coloring."""
    best = ()

    def visit(chosen, candidates):
        nonlocal best
        if len(chosen) > len(best):
            best = chosen

        # Each color class is independent, so a clique takes at most one vertex
        # from each. The color of each vertex bounds its whole prefix.
        order = []
        uncolored = candidates
        color = 0
        while uncolored:
            color += 1
            available = uncolored
            while available:
                bit = available & -available
                i = bit.bit_length() - 1
                order.append((i, color))
                uncolored ^= bit
                available ^= bit
                available &= ~edges[i]

        for i, bound in reversed(order):
            if len(chosen) + bound <= len(best):
                return
            visit((*chosen, i), candidates & edges[i])
            candidates ^= 1 << i

    visit((), (1 << len(edges)) - 1)
    return best


def report(space, r, show=False):
    edges = graphs(space, r)
    h = r + 1
    # For one fixed erasure choose exactly one table per visible exterior.
    print(f"r={r} h={h} fixed row erasure maximum={len({x[h:] for x in space})}")
    print("neighborhood sizes including center (rows, either, rank) -> centers")
    counts = Counter(
        tuple(len(space) - mask.bit_count() for mask in neighbors)
        for neighbors in zip(*edges.values())
    )
    for sizes, count in sorted(counts.items()):
        print(f"  {sizes} -> {count}")
    for rule, neighbors in edges.items():
        chosen = largest_packing(neighbors)
        print(f"{rule} maximum={len(chosen)} fraction={Fraction(len(chosen), len(space))}")
        if show:
            for i in chosen:
                print("  " + "/".join("".join(map(str, row)) for row in space[i]))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int, help="order 3, 4 or 5")
    parser.add_argument("d", type=int, help="common line sum (1 or 4 at order 5)")
    parser.add_argument("r", type=int, nargs="?", help="radius (default: all from 1 to n-2)")
    parser.add_argument("--show", action="store_true", help="print one optimal family per rule")
    args = parser.parse_args()
    radii = range(1, args.n - 1) if args.r is None else [args.r]
    try:
        space = tables(args.n, args.d)
        print(f"tables={len(space)}")
        for r in radii:
            report(space, r, args.show)
    except ValueError as error:
        parser.error(str(error))
