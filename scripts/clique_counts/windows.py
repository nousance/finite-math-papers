"""Finite short-window check by the four cells of the two largest masks."""

from itertools import product

cap = [0, 1, 2, 2, 3, 3, 4, 4, 4, 5]
recorded = [[set() for w in range(10)] for s in range(5)]


def record(s, value, width):
    if value < 512:
        recorded[s][width].add(value)


def contribution(profile):
    u, v, w, t = profile
    return (1 << t) * ((1 << (u + v + w)) + (1 << v) + (1 << w) + 1)


def profiles(lower, upper):
    return product(*(range(lo, hi + 1) for lo, hi in zip(lower, upper)))


origin = (0, 0, 0, 0)
pairs = triples = 0
near = []
for a in range(9):
    record(1, 1 << a, a)
    for b in range(a + 1):
        for c in range(max(0, a + b - 9), b + 1):
            p = (1 << a) + (1 << b) + (1 << c)
            if p >= 512:
                continue
            h = a + b - c
            record(2, p, h)
            cells = (9 - h, a - c, b - c, c)
            available = [x for x in profiles(origin, cells) if sum(x) <= b]
            for i, x in enumerate(available):
                record(3, p + contribution(x), h + x[0])
                for y in available[:i + 1]:
                    pairs += 1
                    base = p + contribution(x) + contribution(y)
                    lower = tuple(max(0, v + w - g) for v, w, g in zip(x, y, cells))
                    upper = tuple(min(v, w) for v, w in zip(x, y))
                    # An odd total forces the four masks to have empty intersection.
                    if lower[3] == 0:
                        low, high = contribution(lower), contribution(upper[:3] + (0,))
                        if low <= 507 - base <= high:
                            near.append((a, b, c, x, y, low, high, 507 - base))
                    for z in profiles(lower, upper):
                        triples += 1
                        record(4, base + contribution(z), h + x[0] + y[0] - z[0])
print("Pairs and triples", pairs, triples)
print("Near 507", near)
assert (pairs, triples) == (51905, 97263)
assert len(near) == 2 and all(row[-3:] == (4, 6, 5) for row in near)
for s in range(1, 5):
    for w in range(1, 10):
        recorded[s][w] |= recorded[s][w - 1]
print("Single-level sizes", [len(v[9]) for v in recorded[1:]])
assert [len(v[9]) for v in recorded[1:]] == [9, 90, 343, 496]
for w in range(3, 10):
    s = min(4, cap[w])
    required = {v for v in range(1 << w) if v.bit_count() > s}
    print("Width", w, "required", len(required), "missing", required - recorded[s][w])
    assert required - recorded[s][w] == ({507} if w == 9 else set())

for s in range(2, 5):
    for w in range(10):
        for a in range(1, s):
            for h in range(w + 1):
                recorded[s][w].update(
                    u + (v << h)
                    for u in recorded[a][h]
                    for v in recorded[s - a][w - h]
                    if u + (v << h) < 512
                )
print("Several levels", [len(v[9]) for v in recorded[1:]])
assert [len(v[9]) for v in recorded[1:]] == [9, 94, 368, 507]
assert set(range(1, 512)).difference(*(v[9] for v in recorded[1:])) == {507}


def value(masks):
    def common(i):
        intersection = (1 << 10) - 1
        for j, mask in enumerate(masks):
            if i >> j & 1:
                intersection &= mask
        return intersection.bit_count()

    return sum(1 << common(i) for i in range(1, 1 << len(masks)))


assert value((29, 1006, 1008, 992)) == 507
assert value((511, 764, 892, 896)) == 1019
