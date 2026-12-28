"""The doubled pentagon has Boolean rank and binary rank exactly 16."""

from functools import cache

# Labels in order are empty, singletons, pairs by midpoint. Both axes use
# this ordering. A pair has radius 1 on the rows and radius 2 on the columns.
ALL = (1 << 11) - 1
INDICES = range(11)
# For rows centered at zero of size 1 and 2 respectively, list the charges
# of maximal incident blocks sorted by increasing mask up to reflection.
CHARGES = (
    (
        8, 0, 3, 8, 3, 4, 9, 5, 11, 6, 8, 6, 4, 4, 5, 10, 3, 3, 5, 5,
        4, 5, 5, 5, 7, 7, 10, 12, 4, 4, 8, 6, 15, 0, 8, 0, 3, 8, 3, 4,
        9, 4, 9, 5, 11, 4, 4, 5, 5, 10, 4, 5, 8, 3, 3, 4, 5, 5, 10, 4,
        4, 8, 6, 15, 0, 8, 0, 4, 9, 8, 4, 4, 5, 10, 4, 12, 8, 4, 4, 7,
        7, 10, 10, 4, 4, 9, 20, 9, 20,
    ),
    (
        6, 10, 16, 5, 14, 13, 13, 17, 19, 14, 17, 10, 18, 8, 12, 9, 15,
        17, 18, 22, 22, 18, 26, 11, 19, 9, 13, 17, 19, 14, 22, 13, 19, 23,
        27, 17, 24, 10, 20, 15, 23, 18, 28, 22, 32, 4, 8, 13, 14, 13, 14,
        5, 14, 8, 17, 21, 22, 9, 22, 9, 14, 15, 21, 14, 23, 22, 40, 13,
        14, 16, 21, 18, 8, 9, 13, 16, 10, 8, 21, 24, 14, 13, 16, 22, 19,
        27, 18, 26, 26, 19, 27, 20, 30, 23, 32, 28, 54,
    ),
)


def labels(radius):
    return [set()] + [{i} for i in range(5)] + [
        {(i - radius) % 5, (i + radius) % 5} for i in range(5)
    ]


def patterns(left, right):
    return [sum(1 << j for j, t in enumerate(right) if s & t) for s in left]


def classes(patterns, mask):
    groups = {}
    for i, p in enumerate(patterns):
        key = min(p & mask, ~p & mask)
        groups[key] = groups.get(key, 0) | (1 << i)
    return groups.values()


def maximal_tiles():
    rows, cols = labels(1), labels(2)
    a, b = patterns(rows, cols), patterns(cols, rows)
    for r in range(1, ALL + 1):
        for t in classes(b, r):
            if r in classes(a, t):
                yield r, t


def members(mask):
    return (i for i in INDICES if mask >> i & 1)


def key(i, mask, scale):
    # Put line i at midpoint 0. Swapping the axes multiplies vertices by 2.
    def transform(a):
        return (mask & 1) + sum(
            1 << (base + a * (j - i) % 5)
            for base in (1, 6) for j in range(base, base + 5) if mask >> j & 1
        )
    return min(transform(scale), transform(-scale))


def check_partition():
    partition = (
        (101, 91), (373, 1540), (621, 416), (130, 951),
        (650, 1096), (520, 535), (272, 507), (1024, 2047),
    )
    assert len(partition) == 8
    rows = patterns(labels(1), labels(2))
    used = [0] * 11
    for r, t in partition:
        assert 0 < r <= ALL and 0 < t <= ALL
        assert any(r & block == r for block in classes(rows, t))
        for i in members(r):
            assert used[i] & t == 0
            used[i] |= t
    assert used == [ALL] * 11
    print(f"{len(partition)} rank-one sign tiles lift to a partition by {2 * len(partition)} rectangles")


def check_cover():
    tiles = list(maximal_tiles())
    assert len(tiles) == 432
    stars = [
        [{t for r, t in oriented if r >> i & 1} for i in INDICES]
        for oriented in (tiles, [(t, r) for r, t in tiles])
    ]
    weights = {}
    for kind, charges in enumerate(CHARGES):
        assert all(isinstance(w, int) and w >= 0 for w in charges)
        i = 1 + 5 * kind
        keys = sorted({key(i, t, 1) for t in stars[0][i]})
        weights[kind] = dict(zip(keys, charges, strict=True))

    @cache
    def price(axis, i, t):
        if not i:
            return 0
        return weights[(i - 1) // 5][key(i, t, axis + 1)]

    cap = max(
        sum(price(0, i, t) for i in members(r))
        + sum(price(1, j, r) for j in members(t))
        for r, t in tiles
    )
    assert cap == 98
    total = 0
    for axis, lines in enumerate(stars):
        for i, blocks in enumerate(lines):
            by_bit = [
                [(t, price(axis, i, t)) for t in blocks if t >> j & 1]
                for j in INDICES
            ]
            # Pick a block covering the highest uncovered bit, allowing overlap.
            cost = [0]
            for u in range(1, ALL + 1):
                cost.append(min(w + cost[u & ~t] for t, w in by_bit[u.bit_length() - 1]))
            assert cost[ALL] == (0 if i == 0 else 20 if i <= 5 else 54)
            total += 2 * cost[ALL]
    assert total == 1480 > 15 * cap
    print(f"{len(tiles)} maximal tiles, {total} required, at most {cap} per rectangle")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    check_cover()
    check_partition()
