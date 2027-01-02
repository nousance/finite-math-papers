"""Small checks accompanying BasicReview.md. Pass representatives.txt for the split proof."""

import sys
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from pathlib import Path


def lower_six():
    u = (3, 2, 1, 1)
    v = ((3, 3), (2, 1), (1, 1), (1, 0))
    shapes = set()
    for p, q in product(range(4), repeat=2):
        for anchor in (0, 1):
            w = p + q + anchor
            h = u[p] * u[q] if anchor else sum(x * y for x, y in zip(v[p], v[q]))
            assert h * w <= 12
            if h * w == 12:
                shapes.add((h, w, anchor))
                if w == 4:
                    assert {p, q} == {0, 3}
    assert shapes == {(6, 2, 0), (6, 2, 1), (4, 3, 1), (3, 4, 1)}
    bounds = {
        a: max((4 * h * (w % 2) + 3 * w * (h % 2)
                for h in range(1, 10) for w in range(1, 8) if h * w == a), default=None)
        for a in range(6, 12)
    }
    assert [bounds[a] for a in [6, 8, 10, 11]] == [24, 32, 8, None]
    print("Rank 6 lower bound, area-12 shapes and parity estimates checked")


def dimensions():
    graph = {
        3: [(0, 1)],
        4: [(0, j) for j in range(1, 4)],
        5: [(0, j) for j in range(1, 5)] + [(1, 2)],
        6: [(i, j) for i in range(2) for j in range(i + 1, 6)],
    }
    graph[7] = graph[5] + [(i, 6) for i in range(6)]
    for d, target in zip(range(3, 8), (4, 7, 11, 17, 25)):
        def count(edges):
            return sum(all(mask & e != e for e in edges) for mask in range(1, 1 << d))

        pairs = set(combinations(range(d), 2))
        nonedges = pairs - set(graph[d])
        s, c = [count([(1 << i) | (1 << j) for i, j in g]) for g in (graph[d], nonedges)]
        assert min(s, c) == target
        print(f"Rank {d} graph example, {s} by {c}")


def cycle():
    # Columns are indexed by the image of the stable sets under multiplication by two.
    def times_two(x):
        return sum(1 << (2 * i % 5) for i in range(5) if x >> i & 1)

    types = [0] + [1 << i for i in range(5)] + [
        (1 << i) | (1 << ((i + 2) % 5)) for i in range(5)
    ]
    signs = [sum(bool(r & times_two(c)) << i for i, r in enumerate(types)) for c in types]

    def weight(r, c):
        p, q = r.bit_count(), c.bit_count()
        if p > q:
            return weight(times_two(times_two(c)), r)
        if p == 0:
            return int(q == 2)
        edge = times_two(c)
        if p == q == 1:
            return 0 if r == edge else 3
        if p == q == 2:
            return 4 if r & edge else 3
        if r & edge:
            return 1
        return 2 if any((r << s | r >> (5 - s)) & 31 & edge for s in (1, 4)) else 0

    assert sum(weight(r, c) for r in types for c in types) == 225
    values = [0] * 11
    for mask in range(1, 1 << 11):
        groups = Counter()
        for c, v in zip(types, signs):
            groups[min(v & mask, ~v & mask)] += sum(
                weight(r, c) for i, r in enumerate(types) if mask >> i & 1
            )
        h = mask.bit_count() - 1
        values[h] = max(values[h], max(groups.values()))
    assert values == [26, 32, 32, 32, 31, 32, 32, 30, 25, 26, 26]
    print("Rank 7 cycle example, total 450, rectangle cap 32")


def upper_seven():
    for n, bound in ((21, Fraction(4480, 227)), (22, Fraction(2240, 99))):
        c, q, u = Fraction(n - 19, n), Fraction(3, 5), Fraction(1, n)
        assert q >= 2 * c and (1 + q)**2 * (1 - c + u) / ((2 * q - c) / 7 - q**2 * c) == bound
        assert bound < n + 1

    def welch(s, p):
        return p * (s * s - (s - 18)**2) // (s * s - p * (s - 18)**2)

    for s in range(18, 27):
        # Here t >= 2 and s+t >= 24. Small t allows higher rank.
        p = 7 - (max(2, 24 - s) - 1).bit_length()
        assert welch(s, p) == (4, 4, 5, 5, 7, 7, 9, 10, 12)[s-18]
        if s in (23, 24, 25):
            assert welch(s, 7) == (9, 11, 14)[s-23]
            assert welch(s, 6) < s + 1 - 360 // s
    print("Rank 7 upper bound, signed moment and distance estimates checked")


def transpose(rows, width):
    return [sum((r >> j & 1) << i for i, r in enumerate(rows)) for j in range(width)]


def atoms(rows):
    # Every discarded row is an exact disjoint sum of strictly smaller rows.
    pool = set(rows)
    keep = []
    for r in rows:
        if not r:
            continue
        s = next((s for s in pool if s and s != r and s & r == s), 0)
        if not s:
            keep.append(r)
        else:
            assert r ^ s in pool
    return keep


def split(rows):
    # Distinct supports of differences certify independent real directions.
    masks = {x ^ y for x, y in combinations([0, *rows], 2) if (x ^ y).bit_count() <= 6}
    if any(m.bit_count() <= 3 for m in masks):
        return 1
    if any((x | y).bit_count() <= 6 for x, y in combinations(masks, 2)):
        return 2
    return 3


def folded(rows):
    assert len(rows) == 16
    if rows[0] & 1:
        rows = [65535 ^ r for r in rows]
    columns = transpose(rows, 16)
    assert len(set(rows)) == len(set(columns)) == 16
    assert all((65535 ^ v) in pool for pool in (rows, columns) for v in pool)
    r = [i for i, x in enumerate(rows) if not x & 1]
    c = [j for j, y in enumerate(columns) if not y & 1]
    q = [''.join(str(rows[i] >> j & 1) for j in c) for i in r]
    assert q == ['00000000', '00010110', '00010101', '00101010',
                 '00101001', '00111111', '01001110', '01001101']
    cells = Counter()
    for a, b in [('123456', '12'), ('16', '345678'), ('78', '123456'),
                 ('234578', '78'), ('2345', '3456')]:
        pairs = [(int(i) - 1, int(j) - 1) for i, j in product(a, b)]
        s, t = pairs[0]
        assert all((q[i][j] == q[s][j]) == (q[i][t] == q[s][t]) for i, j in pairs)
        cells.update(pairs)
    assert cells == Counter(product(range(8), repeat=2))


def certificates(path):
    count = Counter()
    for index, line in enumerate(Path(path).read_text().splitlines()):
        number, a, b, *rows = map(int, line.split())
        assert index == number and len(rows) == a and all(0 <= r < 1 << b for r in rows)
        for root in rows:
            for j in range(b):
                board = [z ^ ((1 << b) - 1) if z >> j & 1 else z for z in (r ^ root for r in rows)]
                u = atoms(board)
                if len(u) <= 12:
                    count[0] += 1
                    continue
                v = atoms(transpose(u, b))
                if len(v) <= 12:
                    count[0] += 1
                    continue
                u = transpose(v, len(u))
                k = min(split(u), split(v))
                count[k] += 1
                if k == 3:
                    assert len(v) == 16
                    folded(u)
    assert index + 1 == 174 and count == {0: 41528, 1: 115, 2: 56, 3: 2}
    print("Rank 6 census pivots by atoms, one split, two splits and folded tiles", dict(count))


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O")
    lower_six()
    dimensions()
    cycle()
    upper_seven()
    if len(sys.argv) > 1:
        certificates(sys.argv[1])
