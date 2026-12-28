"""The last missing counts in the paper on clique counts, Appendix B.

Use python3 high_tail.py without -O. Only Python's standard library is needed.
Graphs list forbidden pairs. The bits of row v mark the neighbours of v.
"""

from collections import defaultdict
from functools import lru_cache
from itertools import combinations_with_replacement, product
from math import prod


def bits(s):
    while s:
        j = s & -s
        yield j.bit_length() - 1
        s -= j


def graph(n, edges):
    rows = [0] * n
    for x, y in edges:
        assert 0 <= x < n and 0 <= y < n and x != y
        rows[x] |= 1 << y
        rows[y] |= 1 << x
    return tuple(rows)


def join(g, s, leaves):
    """Add a vertex with neighbour set s plus the specified number of new leaves."""
    n = len(g)
    assert leaves >= 0 and 0 <= s < (1 << n)
    last = 1 << (n + leaves)
    return (
        tuple(row | (last if s >> i & 1 else 0) for i, row in enumerate(g))
        + (last,) * leaves
        + ((last - (1 << n)) | s,)
    )


def counts(g):
    """Entry s counts the independent sets of the subgraph induced by s."""
    out = [1]
    for s in range(1, 1 << len(g)):
        first = s & -s
        rest = s - first
        out.append(out[rest] + out[rest & ~g[first.bit_length() - 1]])
    return out


def transitive(rows):
    return all(not (rows[y] & ~row) for row in rows for y in bits(row))


def orientations(g):
    edges = [(i, j) for i, row in enumerate(g) for j in bits(row) if i < j]
    for signs in product((0, 1), repeat=len(edges)):
        rows = [0] * len(g)
        for pair, sign in zip(edges, signs):
            rows[pair[sign]] |= 1 << pair[1 - sign]
        if transitive(rows):
            yield rows


def models(t):
    """Record the three factors and the admissible free-point types."""
    graphs = [graph(t + 1, ((0, i) for i in range(1, t + 1)))]
    if t == 3:
        graphs.append(graph(4, ((0, 1), (2, 3))))
    x, y, free = t + 1, t + 2, t + 3
    all_points = (1 << x) - 1
    for g in graphs:
        count = counts(g)
        base = list(orientations(g))
        for a, b, xy in product(range(1 << x), range(1 << x), (False, True)):
            factors = count[a], count[b], 0 if xy else count[a & b]
            possible = set()
            # Insist x and y each lie entirely above or below their misses.
            for rel, low_x, low_y in product(base, (False, True), (False, True)):
                for low in (x, y) if xy else (None,):
                    order = rel + [0, 0]
                    if xy:
                        order[low] |= 1 << (x + y - low)
                    for v, below, mask in [(x, low_x, a), (y, low_y, b)]:
                        for i in bits(all_points ^ mask):
                            if below:
                                order[v] |= 1 << i
                            else:
                                order[i] |= 1 << v
                    if not transitive(order):
                        continue
                    valid = 0
                    for seen in range(4):
                        trial = order + [0]
                        for v, below, flag in [(x, low_x, 1), (y, low_y, 2)]:
                            if not seen & flag:
                                if below:
                                    trial[v] |= 1 << free
                                else:
                                    trial[free] |= 1 << v
                        if transitive(trial):
                            valid |= 1 << seen
                    possible.add(valid)
            yield factors, possible


def small_remainders():
    """Reduce each supported free-point type to one representative."""
    expected = [
        [7, 7, 14, 14, 10, 10],
        [13, 13, 35, 35, 31, 31],
        [22, 22, 87, 87, 88, 88],
        [26, 81],
    ]
    for t in (1, 2, 3, 4):
        graph_factors, order_factors = set(), set()
        for factors, possible in models(t):
            if t < 4 or factors[2] == 0:
                graph_factors.add(factors)
            order_factors.update((factors, types) for types in possible)
        row = []
        for a, b in [(0, 0), (1, 0), (1, 1)]:
            for z in (0, 1):
                if t == 4 and (b or not z):
                    continue

                def record(factors, u, v, w):
                    x, y, xy = factors
                    first = x << (u + w)
                    second = y << (v + w)
                    return first + second + (xy << w), a * first, b * second

                # For two singletons we can nest the visible sets, hence b = 0.
                required = {record(q, a, b, 0) for q in graph_factors if q[2] or not b}
                supplied = set()
                support = z + 2 * a + 4 * b
                for types in combinations_with_replacement(range(4), z + a + b):
                    used = support | sum(1 << j for j in set(types))
                    u, v, w = (types.count(i) for i in (1, 2, 3))
                    for factors, allowed in order_factors:
                        if not used & ~allowed:
                            supplied.add(record(factors, u, v, w))
                assert required <= supplied, (t, a, b, z, required - supplied)
                row.append(len(required))
        assert row == expected[t - 1]
        print("star", t, "required triples", *row)


def degree(g):
    return max((row.bit_count() for row in g), default=0)


@lru_cache(None)
def short_components():
    components = [
        graph(n, ((j, (j + 1) % n) for j in range(n - 1 + cycle)))
        for cycle in (0, 1)
        for n in range(2 + cycle, 8 - cycle)
    ]
    return {g: counts(g)[-1] for g in components}


def paths_and_cycles():
    components = short_components()
    for k in range(5):
        for pieces in combinations_with_replacement(components, k):
            g = ()
            for part in pieces:
                g += tuple(row << len(g) for row in part)
            yield g, prod(components[p] for p in pieces)


@lru_cache(None)
def residuals(c, d):
    """All graphs up to isolates and labelling with 128p > c and degree <= d.

    Keep repetitions. In a returned pair, the second entry is the count.
    """
    if c >= 128:
        return ()
    if d == 2:
        return tuple((g, a) for g, a in paths_and_cycles() if a * 128 > c << len(g))
    out = list(residuals(c, d - 1))
    for g, a in residuals(2 * c - (128 >> d), d):
        table = counts(g)
        full = (1 << len(g)) - 1
        forbidden = sum(1 << j for j, row in enumerate(g) if row.bit_count() == d)
        for s in range(1 << len(g)):
            leaves = d - s.bit_count()
            if leaves < 0 or s & forbidden:
                continue
            total = (a << leaves) + table[full ^ s]
            if 128 * total > c << (len(g) + leaves + 1):
                out.append((join(g, s, leaves), total))
    return tuple(out)


def one_vertex():
    # p(H) / 2 = r / 32768. Thus p(F) = r / 32768 + b / 2^m.
    threshold = 35 * 128
    # Per degree, count cores, maximum order, subsets, passing subsets,
    # transitive orientations and failed searches after merging duplicates.
    rows = [[0] * 6 for _ in range(8)]
    possible = defaultdict(set)
    required = defaultdict(set)
    collisions = set()
    for d in range(8):
        row = rows[d]
        for g, total in residuals(35 - (128 >> max(5, d)), max(2, d)):
            if degree(g) != d:
                continue
            h = len(g)
            assert h <= 14
            r = total << (14 - h)
            row[0] += 1
            row[1] = max(row[1], h)
            table = counts(g)
            assert total == table[-1]
            # The maximum degree after adjoining x, away from x.
            deg = [v.bit_count() for v in g]
            top = sum(1 << j for j, v in enumerate(deg) if v == d)
            for s, b in enumerate(table):
                row[2] += 1
                # Solve r/32768 + b/2^m = 35/256 + 23/2^N.
                # For m >= N >= 16, b/2^(m-N) must be odd.
                odd = b // (b & -b)
                if r == threshold:
                    if odd == 23:
                        collisions.add((r, b))
                elif (23 - odd) % (r - threshold) == 0:
                    v = (23 - odd) // (r - threshold)
                    assert v < 2 or v & (v - 1), (r, b, v)
                min_degree = max(5, d + bool(top & ~s))
                m = max(16, 1 + s.bit_count() + min_degree)
                if (r << (m - 15)) + b > threshold << (m - 15):
                    required[r, b].add((d, m))
                    row[3] += 1
            # Every up-set is the upward closure of some antichain.
            for rel in orientations(g):
                row[4] += 1
                closed = {0}
                for j, v in enumerate(rel):
                    block = v | (1 << j)
                    closed |= {s | block for s in closed}
                for s in closed:
                    possible[r].add((table[s], h))

    bad = set()
    for (r, b), targets in required.items():
        limit = min(
            (
                h + q
                for q in range((b & -b).bit_length())
                for h in range(15)
                if (b >> q, h) in possible[r]
            ),
            default=1000,
        )
        for d, m in targets:
            if limit >= m:
                bad.add((r, b, m))
                rows[d][5] += 1
    assert bad == {(threshold, 23, 16), (277 * 16, 132, 16), (139 * 32, 66, 16)}
    assert collisions == {(threshold, 23)}
    assert not any(b // (b & -b) == 23 for b, h in possible[threshold])
    assert [r[0] for r in rows] == [1, 4, 31, 238, 156, 164, 205, 77]
    assert [r[1] for r in rows] == [0, 8, 9, 9, 10, 12, 14, 13]
    assert [r[3] for r in rows] == [1, 340, 1712, 8576, 13728, 28880, 37854, 51364]
    assert [r[4] for r in rows] == [1, 30, 212, 814, 460, 470, 474, 210]
    assert sum(len(keys) for keys in possible.values()) == 5657
    assert sum(len({m for _, m in targets}) for targets in required.values()) == 2292
    print("degree cores max_size subsets passing orientations failures")
    for d, row in enumerate(rows):
        print("degree", d, *row)
    print("failed triples", sorted(bad))
    print("family coincidences", sorted(collisions))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Rerun without optimization to check every assertion.")
    small_remainders()
    one_vertex()
