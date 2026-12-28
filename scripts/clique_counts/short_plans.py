"""Check both sets of numerical ranges using the stronger set only."""

from math import prod
from fractions import Fraction

rates = (
    (10, 2, 3), (216, 7, 10), (357, 3, 4), (468, 4, 5), (1253, 9, 10),
    (3210, 19, 20), (9791, 49, 50), (22153, 99, 100), (50809, 199, 200),
)
cases = (
    (512, 412), (1024, 909), (1153, 1036), (2048, 1907), (4096, 3926),
    (8192, 8008), (16384, 16182), (65536, 65292),
)
Z = 130416
large = 10 ** 8


def need(z):
    return min(
        [max(n0, (z * b + a - 1) // a) for n0, a, b in rates]
        + [v for v, e in cases if z < e],
    )


def window(w):
    assert w > 0
    q, r = divmod(w - 1, 9)
    return 4 * q + (1, 2, 2, 3, 3, 4, 4, 4, 5)[r]


blocks = []
for ell in range(4, 16):
    g = (ell - 1).bit_length()
    q = 1 << ell
    for t in range(1, 6):
        c = t * (2 * g + 3) - 1
        d = t * q
        R = q + t * (2 * g + 2)
        x = ell + 1 + 2 * g + 2 * t
        blocks.append((c, d, R, x, t))
        w = [3 * t, 2 * t] + [t << j for j in range(1, ell)] + [2 * t] * (2 * g)
        factor = (2 * t + 1) * prod(1 + Fraction(1, 1 << i) for i in w)
        assert factor <= (34 if t == 1 else Fraction(31, 2))

pending = {}
records = {}


def enter(b, L, R, X, t):
    index = b + R + 6
    if index > Z:
        return
    if t >= 2:
        rec = records.setdefault(index, {})
        rec[b % 9] = min(rec.get(b % 9, large), X - 4 * (b // 9))
    bucket = pending.setdefault(b, {})
    j = R.bit_length() - 1
    bucket[j] = min(bucket.get(j, (large,)), (X, R, -L))


for c, d, R, x, t in blocks:
    if t <= 2 and c in (8, 10, 17):
        enter(c + d, min(55, d), R, c + x, t)

retained = 0
for b in range(Z + 1):
    kept = pending.pop(b, {})
    retained += len(kept)
    for X, R, minus_L in kept.values():
        for c, d, R2, x, t in blocks:
            if c <= -minus_L and R <= d:
                enter(b + d, min(55, d - R), R2, X + x, t)
assert retained == 228621
assert not pending
best = {}
ties = []
for z in range(6, Z + 1):
    n = need(z)
    assert n <= 2 ** 17 and n < 2 * z
    for j, value in records.pop(z, {}).items():
        best[j] = min(best.get(j, large), value)
    cost = min([z + window(z)] + [
        z + 5 + x + window(z - 2 - j)
        for j, x in best.items()
    ])
    assert cost <= n, (z, n, cost)
    if cost == n:
        ties.append(z)
print(retained, "triples", len(ties), "ties at", *ties)
assert len(ties) == 28
