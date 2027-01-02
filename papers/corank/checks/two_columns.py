"""Integer checks for the singular square in Appendix H of Paper 1."""
from functools import lru_cache
from itertools import chain, combinations, product
from math import gcd


if not __debug__:
    raise RuntimeError("Enable assertions.")


def omit(a, i):
    return a[:i] + a[i + 1:]


@lru_cache(maxsize=300_000)
def det(a):
    if not a:
        return 1
    return sum(
        (-1)**i * t * det(tuple(omit(row, i) for row in a[1:]))
        for i, t in enumerate(a[0]) if t
    )


def dot(a, b):
    return sum(x * y for x, y in zip(a, b, strict=True))


def primitive(v):
    h = gcd(*v)
    return tuple(t // h for t in v)


def area_squared(block):
    """Dual maximal minors give the two-plane in primitive coordinates."""
    m = len(block) + 2
    minors = tuple(
        det(tuple(omit(omit(c, j), i) for c in block))
        for i, j in combinations(range(m), 2)
    )
    v = primitive(minors)
    return dot(v, v)


def check_square(cols):
    """Return the gcds tested on the all-cofactors-nonzero event."""
    if det(cols):
        return []
    n = len(cols)
    cof = tuple(tuple(
        (-1)**(i + j) * det(tuple(omit(c, i) for c in omit(cols, j)))
        for j in range(n)
    ) for i in range(n))
    if not all(chain.from_iterable(cof)):
        return []
    x = primitive(tuple(row[0] for row in cof))
    z = primitive(cof[0])
    if dot(x, x) > dot(z, z):
        x, z = z, x
        cols = tuple(zip(*cols))
    assert all(dot(x, c) == 0 for c in cols)
    assert all(dot(z, r) == 0 for r in zip(*cols))

    tested = []
    k = max(range(n), key=lambda i: abs(z[i]))
    adjusted = tuple(c[0] * t for c, t in zip(cols, z, strict=True))
    assert sum(adjusted) == 0
    for j in range(n):
        if j == k:
            continue
        g = gcd(z[j], z[k])
        block = tuple(c for i, c in enumerate(cols) if i not in (j, k))
        area2 = area_squared(block)
        assert dot(x, x)**2 <= area2 * (n * g)**2
        tested.append(g)

        if g == 1:
            continue
        for l in range(n):
            if l in (j, k):
                continue
            labels = [i for i in range(n) if i not in (j, k, l)]
            v = tuple(adjusted[i] % g for i in labels)
            assert gcd(g, *v) == 1
            for r in range(1, n):
                scale = cols[l][0] * cols[l][r]
                bits = tuple((1 - scale * cols[i][0] * cols[i][r]) // 2 for i in labels)
                assert dot(bits, v) % g == 0
    return tested


def normalized(n):
    """Normalize the first row and one distinguished column to +1.

    Equal or opposite columns force a zero cofactor for n > 2.
    Ignore permutations of the remaining distinct columns.
    """
    first = (1,) * n
    pool = [(1, *r) for r in product((-1, 1), repeat=n - 1)]
    count = good = shared = 0
    for rest in combinations(pool[:-1], n - 1):
        count += 1
        values = check_square((first, *rest))
        good += bool(values)
        shared += sum(d > 1 for d in values)
    print(f"n={n}  normalized={count}  full support={good}  pairs with gcd>1={shared}")
    return good, shared


def shared_divisors():
    """A prime power and a product of distinct primes, also after transposition."""
    examples = [
        (4, [
            "+++++++++", "-----++++", "--+++--++", "++----+-+", "---+++---",
            "-++-++---", "+-+---+--", "+------+-", "-+-+-----",
        ]),
        (6, [
            "++++++++++", "------++++", "---+++-+++", "-++-++---+", "--++-+----",
            "+--++-+---", "++----+-+-", "++--+++++-", "+-+------+", "-+++---+--",
        ]),
    ]
    for divisor, rows in examples:
        a = tuple(tuple(1 if x == "+" else -1 for x in s) for s in rows)
        values = check_square(tuple(zip(*a)))
        assert divisor in values
        signed = tuple(tuple(t * (-1)**(i+j) for i, t in enumerate(s)) for j, s in enumerate(a))
        assert values == check_square(signed)
        print(f"n={len(a)}  common divisors={values}")


def unit_orbits():
    """Count eligible pairs first by vector and then by block at d = 4."""
    d = 4
    rows = list(product(range(2), repeat=d-1))
    maximum = {}
    charge = 0
    for a in range(2, 9):
        units = [t for t in range(a) if gcd(t, a) == 1]
        by_block = {}
        tests = 0
        for v in product(range(a), repeat=d-1):
            if gcd(a, *v) != 1:
                continue
            passing = [r for r in rows if dot(r, v) % a == 0]
            if a * d**2 * len(passing) > (d**2 + 1) * len(rows):
                continue
            orbit = {tuple(t*x % a for x in v) for t in units}
            assert len(orbit) == len(units)
            tests += len(passing)**(d+1)
            for block in product(passing, repeat=d+1):
                by_block[block] = by_block.get(block, 0) + 1
                maximum[block] = a
        assert tests == sum(by_block.values())
        assert all(t % len(units) == 0 for t in by_block.values())
        charge += a * tests // len(units)
    blocks = list(product(rows, repeat=d+1))
    cost = sum(maximum.get(b, 1) for b in blocks)
    assert cost <= len(blocks) + charge
    print(f"blocks={len(blocks)}  sum of maxima={cost}  orbit bound={len(blocks) + charge}")
    return cost, charge


if __name__ == "__main__":
    for n, count in [(4, 0), (5, 0), (6, 90)]:
        assert normalized(n) == (count, 0)
    shared_divisors()
    assert unit_orbits() == (39_936, 17_636)
