"""Realize an exact integer by graphs as in the paper on clique counts, section 8.

The constructor uses block sums to choose data bits and correct high bits.
As a script it emits a linear map as pairs of coordinate indices. The first
line is the input dimension. The target is never passed to the verifier.
"""

from itertools import combinations

from clique_blocks import address, all_subsets, graph, indices, model, plan, validate


def schedule(z):
    """Return n, m, blocks covering every target in [2^z, 2^(z+1)) above n.

    Use the uniform bound in section 5 if it improves the elementary
    construction. Each nonempty outside clique lies in a unique block,
    uses an arbitrary slot set, and takes at most one selector.
    """
    assert z >= 0
    if z >= 64:
        L = (z - 1).bit_length()
        u = (L - 1).bit_length()
        m = z - 5 * L
        blocks = plan(m, L.bit_length(), L // u)
        b = validate(m, blocks)
        extra = sum(ell + 2 * g + t for _, ell, t, g in blocks)
        n = (z - 1) + extra + (z - b + 2)
        outside = sum((t + 1) * (1 << (ell + 2 * g)) - 1 for _, ell, t, g in blocks)
        if n < 2 * z and outside <= 1 << (z - 1 - m):
            return n, m, blocks
    return 2 * z, 0, []


def invert(m, blocks, target):
    """At each step toggle one bit only if the next low digit is wrong."""
    b = validate(m, blocks)
    word = 0
    current = model(m, blocks, 0)
    for a, ell, t, g in blocks:
        q = 1 << ell
        full = (1 << (ell + 2 * g)) - 1
        for i in range(t):
            # Each affected term doubles. Track the number of earlier
            # enabled data vertices visible from each partial choice.
            enabled = {}
            for v in range(q):
                j = a + i * q + v
                assert (current - target) % (1 << j) == 0
                if not (current - target) & (1 << j):
                    continue
                word |= 1 << j
                for s in all_subsets(address(ell, g, v)):
                    missing = full ^ s
                    base = a - g + i * q + (missing & (q - 1)) + (missing >> ell).bit_count()
                    seen = enabled.get(s, 0)
                    current += 1 << (base + seen)
                    enabled[s] = seen + 1
    assert (current - target) % (1 << b) == 0
    assert current == model(m, blocks, word)
    return word


def attach(rows, neighbours):
    v = len(rows)
    assert 0 <= neighbours < 1 << v
    for i in indices(neighbours):
        rows[i] |= 1 << v
    rows.append(neighbours)


def pad(rows, n):
    """Erdős and Erné, p. 236. Replace an edge by a vertex."""
    assert len(rows) <= n
    while len(rows) < n:
        x = next(i for i, row in enumerate(rows) if row)
        y = next(indices(rows[x]))
        common = rows[x] & rows[y]
        rows[x] ^= 1 << y
        rows[y] ^= 1 << x
        attach(rows, common)
    return tuple(rows)


def realize(target, n, m, blocks):
    """Use a feasible block plan for q=floor(log2 target) or no plan
    and the elementary q-clique construction at small orders.
    """
    assert n < target <= 1 << n
    q = target.bit_length() - 1
    if not blocks:
        assert m == 0
        rows = [((1 << q) - 1) ^ (1 << i) for i in range(q)]
        for j in indices(target - (1 << q)):
            attach(rows, (1 << j) - 1)
        return pad(rows, n)

    b = validate(m, blocks)
    assert b <= m <= q - 1
    word = invert(m, blocks, target)
    rows = list(graph(m, blocks, word))
    core = (1 << m) - 1
    for _ in range(q - 1 - m):
        attach(rows, core)
        core |= 1 << (len(rows) - 1)
    current = (1 << (q - 1)) + model(m, blocks, word) - (1 << m)
    gap = target - current
    assert 0 <= gap < 1 << (q + 1) and gap % (1 << b) == 0
    clique = list(indices(core))
    for j in indices(gap):
        if j == q:
            attach(rows, core)
            attach(rows, core)
        else:
            attach(rows, sum(1 << i for i in clique[:j]))
    return pad(rows, n)


def coordinates(k, target):
    """Output x_i+x_j for each pair (i,j), in addition to the input itself."""
    if not 1 <= target <= 1 << k:
        raise ValueError("The target must lie between one and 2^k")
    if target <= k:
        yield from combinations(range(target - 1), 2)
        for i in range(target - 1, k):
            yield i, i
        return
    n, m, blocks = schedule(target.bit_length() - 1)
    if k < n:
        raise ValueError(f"This uniform schedule uses {n} inputs. A smaller plan may exist.")
    rows = realize(target, k, m, blocks)
    for i, row in enumerate(rows):
        later = (1 << k) - (1 << (i + 1))
        for j in indices(later & ~row):
            yield i, j


def emit():
    from argparse import ArgumentParser

    parser = ArgumentParser(
        description="Print the input dimension and all pairs of indices for the output sums."
    )
    parser.add_argument("--dimension", type=int, default=1153)
    parser.add_argument("--target", type=int, default=10**300 + 2026)
    args = parser.parse_args()
    if args.dimension < 0:
        parser.error("negative input dimension")
    try:
        pairs = list(coordinates(args.dimension, args.target))
    except ValueError as exc:
        parser.error(str(exc))
    print(args.dimension)
    for i, j in pairs:
        print(i, j)


if __name__ == "__main__":
    emit()
