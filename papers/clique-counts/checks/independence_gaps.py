"""Exact checks for The first two gaps below a power of two.

Plain invocation uses only Python. An optional argument is a spectrum file
from connected_graphs.cpp with cutoff 4095/32768. Each row is the order,
cutoff count and the complete increasing list of counts above the cutoff.
"""
import itertools
import random
import sys
from functools import cache
from pathlib import Path


def run(m):
    return (1 << m) - 1


def spectrum(path):
    rows = [list(map(int, line.split())) for line in path.read_text().splitlines()]
    assert [r[0] for r in rows] == list(range(2, len(rows) + 2))
    assert rows[-1][0] >= 16
    for n, threshold, *counts in rows:
        assert threshold == (4095 * (1 << n) + 32767) // 32768
        assert counts == sorted(set(counts))
        assert threshold <= counts[0] and counts[-1] == 1 << n
        for k in range(1, 4):
            h = 1 << (k - 1)
            lower = (1 << (n + 3*h)) - (1 << n)
            found = [x for x in counts if lower <= x << (3*h+k) < 1 << (n+3*h)]
            expect = [run(v) << (n - k - v) for v in (3*h, 4*h) if n >= k+v]
            assert found == expect, (n, k, found, expect)
    print(f"Graph spectrum through {n} vertices checked at all three thresholds.")


def two_cnf():
    # Build all conjunctions of all possible units and pairs on five bits.
    n = 5
    full = run(1 << n)
    bits = [sum(1 << x for x in range(1 << n) if x >> j & 1) for j in range(n)]
    literals = bits + [full ^ f for f in bits]
    tables = {full}
    for x, y in itertools.combinations_with_replacement(literals, 2):
        tables.update({f & (x | y) for f in tables})
    lower = sorted({f.bit_count() for f in tables if f.bit_count() < 16})
    assert lower[-2:] == [14, 15]
    winners = {f for f in tables if f.bit_count() == 15}
    expected = set()
    for p in itertools.permutations(bits):
        for signs in range(32):
            a, b, c, d, e = [x ^ (full if signs >> i & 1 else 0) for i, x in enumerate(p)]
            expected.add((a | b) & (c | d) & (c | e))
    assert winners == expected
    print(f"{len(tables):,} distinct 2-CNF events on five bits, {len(winners)} extremal.")


def count(graph, keep=None):
    """Include or exclude a vertex of maximum remaining degree."""
    @cache
    def num(mask):
        if not mask:
            return 1
        i = max(indices(mask), key=lambda v: (mask & graph[v]).bit_count())
        if not (graph[i] & mask):
            return 1 << mask.bit_count()
        others = mask ^ (1 << i)
        return num(others) + num(others & ~graph[i])
    return num(run(len(graph)) if keep is None else keep)


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask ^= bit


def symmetric(below):
    """The input records all strict predecessors. Check transitivity."""
    g = below.copy()
    for v, mask in enumerate(below):
        assert not mask >> v & 1
        for x in indices(mask):
            assert below[x] & ~mask == 0
            g[x] |= 1 << v
    return g


def attach(order, size, ideal):
    """Put the center under the new leaves and the complement of the ideal."""
    for x in indices(ideal):
        assert order[x] & ~ideal == 0
    center = len(order)
    order.append(0)
    order.extend([0] * size)
    for v in range(len(order)):
        if v != center and not (ideal >> v & 1):
            order[v] |= 1 << center
    return center


def increment(order, bottom):
    if bottom:
        return attach(order, 1, 0)
    order.append(0)
    order.append(run(len(order)))
    return len(order) - 2


def endpoints():
    order = []
    assert count(order) == 1
    for k in range(9):
        leaves = 1 << k
        if k:
            other = order.copy()
            attach(other, leaves // 2, old_prefix)
            assert len(other) == k + 3*leaves//2
            assert count(symmetric(other)) == run(3*leaves//2)
        old_prefix = run(len(order))
        attach(order, leaves, old_prefix)
        assert len(order) == k + 2*leaves
        assert count(symmetric(order)) == run(2*leaves)
    for i in range(1, 6):
        # Every possible retained width with center present. Omitting a
        # center only adds a power-of-two multiplier, represented here by 1.
        n = 1 << i
        cases = {1}
        for width in (1 << j for j in range(i)):
            factors = [1] + [(1 << v) + 1 for v in range(width + 1)]
            cases = {x * y for x in cases for y in factors}
        assert run(n) in cases
        assert all(2*x.bit_count() <= n for x in cases - {run(n)})
    print("Both graph and order constructions through k=8 verified.")


def bipartite():
    for a in range(10):
        for j in range(a + 1):
            m = 4 * (1 << a) + (1 << j)
            gate = run(a - j) << 3
            masks = [1, 6, 3 | gate, 5 | gate]
            private = [4 * (1 << i) + ((1 << i) >> (a - j)) for i in range(a)]
            assert len(masks) + sum(private) == m - 1
            total = 0
            for chosen in range(1 << (a + 3)):
                free = sum(not (mask & chosen) for mask in masks)
                free += sum(v for i, v in enumerate(private) if not (chosen >> (i+3) & 1))
                total += 1 << free
            assert total == run(m)
    print("55 optimal bipartite instances checked.")


def nested(y, templates):
    # Each word is supplied as a mask of the positions retained in the
    # largest template. This makes the chosen embeddings explicit.
    word, masks = templates
    length = len(word)
    assert all((w | v) == v for w, v in zip(masks, masks[1:]))
    assert all(w & 1 and all(c == "0" or w >> i & 1 for i, c in enumerate(word)) for w in masks)
    subwords = [''.join(c for i, c in enumerate(word) if w >> i & 1) for w in masks]
    sizes = [1] * len(masks)
    ideals = [0] * len(masks)
    order = []
    rep = bin(y + 1)[2:]
    assert len(rep) >= length + 2
    r = int(rep[:2], 2) - 1
    if r == 2:
        increment(order, False)
    for step, digit in enumerate(rep[2:], start=3):
        start = attach(order, r, run(len(order)))
        r *= 2
        index = step - len(rep) + length - 1
        one = index >= 1 and word[index] == "1"
        base = increment(order, one)
        if index >= 1:
            for i, mask in enumerate(masks):
                if mask >> index & 1:
                    ideals[i] |= run(sizes[i] + 1) << start
                    sizes[i] *= 2
                    if one:
                        ideals[i] |= 3 << base
                        sizes[i] += 1
        r += 1
        if digit == '1':
            increment(order, False)
            r += 1
    assert r == y and count(symmetric(order)) == run(y)
    assert sizes == [int(t, 2) for t in subwords]
    assert all((u | v) == v for u, v in zip(ideals, ideals[1:]))
    for size, keep in reversed(list(zip(sizes, ideals))):
        assert count(symmetric(order), keep) == run(size)
        attach(order, size, keep)
        r += size
        assert count(symmetric(order)) == run(r)
        increment(order, False)
        r += 1
    assert count(symmetric(order)) == run(r)


def check_orders():
    for y in range(31, 63):
        nested(y, ("1001", [9, 11, 15]))
    for y in (63, 70, 96, 108, 126):
        nested(y, ("10101", [21, 29, 31]))
        nested(y, ("11010", [11, 27, 31]))
    print("42 nested preparations and their reverse-order uses verified.")

def check_edits():
    """Check offsets, paired edits and corrections together at a finite scale."""
    b, d, end = 5, 1, 1200
    rng = random.Random(8421)
    grid = list(range(0, end, d))
    words = list(range(1 << b))
    template = int("1" + "".join(format(x, f"0{b}b") for x in reversed(words)), 2)
    values = [template] * len(grid)
    offsets = [[w * b for w in words] for _ in grid]
    edits = 0
    skipped = []

    def total():
        return sum(v << j for j, v in zip(grid, values))

    def insert(w, i):
        nonlocal edits
        edits += 1
        for k in range(i, len(grid)):
            p = offsets[k][w]
            assert (values[k] >> p) & run(b) == w
            values[k] += (values[k] >> p) << p
            for v in range(w, len(words)):
                offsets[k][v] += 1

    # Place several zeros in a single gap so the final jumps skip windows.
    for _ in range(8):
        insert(0, 730)
    low = 180
    target = rng.getrandbits(end)
    extras = (target - total()) % (1 << low)
    corrected = paired = 0
    for L in range(low, end - b + 1, b):
        before = total()
        assert (target - before - extras) % (1 << L) == 0
        options = [[], []]
        for w in words:
            match = next((i for i, j in enumerate(grid) if L <= j + offsets[i][w] < L+2*d), None)
            if match is None:
                skipped.append((w, L))
                continue
            shift = grid[match] + offsets[match][w] - L
            exponent = L + shift
            multiplier = sum(1 << (grid[j] + offsets[j][w] - exponent)
                             for j in range(match, min(match + b, len(grid)))
                             if grid[j] + offsets[j][w] - exponent < b)
            assert multiplier % 2 == 1 and multiplier.bit_count() <= 1 + b // d
            options[int(w >= len(words)//2)].append((w, match, w * multiplier << shift))
        if min(map(len, options)) >= len(words)//4:
            high, lower = (rng.choice(opts) for opts in reversed(options))
            insert(*high[:2])
            insert(*lower[:2])
            observed = total() - before
            assert (observed - ((high[2]+lower[2]) << L)) % (1 << (L+b)) == 0
            paired += 1
        extras += (((target - total() - extras) >> L) & run(b)) << L
        corrected += 1
    assert (target - total() - extras) % (1 << end) == 0
    assert skipped and len(skipped) <= len(words) * edits // d
    for w, L in skipped:
        assert all(not L <= grid[j] + off[w] < L+2*d for j, off in enumerate(offsets))
    print(f"{corrected} blocks, {paired} paired edits and {len(skipped)} persistent misses checked.")


def check_reserves():
    # Exactly the possible signed digit multiplicities in a four-bit run.
    for width in (1, 2, 3, 4):
        for errors in itertools.product(range(-2, 3), repeat=width):
            amount = (2 << width) + sum(x << i for i, x in enumerate(errors))
            assert 0 < amount < 1 << (width+2)
            assert amount.bit_count() <= width+2
    print("All signed-error multiplicities checked through width four.")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run these checks with assertions enabled")
    if len(sys.argv) > 1:
        spectrum(Path(sys.argv[1]))
    endpoints()
    bipartite()
    check_orders()
    check_edits()
    check_reserves()
    two_cnf()
