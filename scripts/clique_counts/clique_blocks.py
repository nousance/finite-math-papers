"""Small graph realizations of the blocks in the paper on clique counts, section 5.

A block is (a, ell, t, g). Vertex sets are Python integer masks. Counts
include the empty clique. The planner uses arbitrary-size integer arithmetic.
"""

from functools import lru_cache
from itertools import combinations


def indices(mask):
    while mask:
        bit = mask & -mask
        yield bit.bit_length() - 1
        mask -= bit


def all_subsets(full):
    mask = full
    while mask:
        yield mask
        mask = (mask - 1) & full
    yield 0


def address(ell, g, v):
    """Slots selected for zero bits, plus the binary size check."""
    assert 0 <= v < 2**ell
    payload = ((1 << ell) - 1) ^ v
    size = payload.bit_count()
    return payload | sum(1 << (ell + 2 * i + ((size >> i) & 1)) for i in range(g))


def validate(m, blocks):
    last = 0
    for a, ell, t, g in blocks:
        assert a == last and a >= g and t >= 1 and 2**g >= ell + 1
        assert a + (t + 1) * 2**ell + g - 1 <= m
        last = a + t * 2**ell
    return last


def model(m, blocks, word, padding=0):
    """Count cliques by a sum over the selected block vertices."""
    result = (1 << m) + padding
    for a, ell, t, g in blocks:
        q = 1 << ell
        full = (1 << (ell + 2 * g)) - 1
        codes = [address(ell, g, v) for v in range(q)]
        # For no selector, the prefix has maximum length. Data neighbours
        # then depend only on W. Count the empty choice just once, globally.
        for s in all_subsets(full):
            missing = full ^ s
            extra = (missing & (q - 1)) + (missing >> ell).bit_count()
            visible = [v for v, code in enumerate(codes) if s & code == s]
            if s:
                result += 1 << (a - g + (t - 1) * q + extra + len(visible))
            for i in range(t):
                enabled = sum((word >> (a + i * q + v)) & 1 for v in visible)
                result += 1 << (a - g + i * q + extra + enabled)
    return result


def graph(m, blocks, word, padding=0, *, bad_checks=False, release=True):
    """Construct the actual graph. Two optional faults are negative controls."""
    rows = [0] * (m + sum(ell + 2 * g + t for _, ell, t, g in blocks) + padding)

    def edge(x, y):
        assert x != y
        rows[x] |= 1 << y
        rows[y] |= 1 << x

    def complete(vertices):
        for x, y in combinations(vertices, 2):
            edge(x, y)

    complete(range(m))
    start = m
    for a, ell, t, g in blocks:
        q = 2**ell
        w = list(range(start, start + ell + 2 * g))
        start += len(w)
        selectors = list(range(start, start + t))
        start += t
        complete(w)
        for i, v in enumerate(selectors):
            for y in w:
                edge(v, y)
            for y in range(a - g + i * q):
                edge(v, y)
        cursor = a - g + (t - 1) * q
        for v in range(cursor):
            for y in w:
                edge(v, y)
        for j, slot in enumerate(w):
            size = 2**j if j < ell else 1
            for v in range(cursor, cursor + size):
                for y in selectors + w:
                    if y != slot or (not release and j >= ell):
                        edge(v, y)
            cursor += size
        for v in range(q):
            zero = [w[j] for j in range(ell) if not (v >> j) & 1]
            for slot in zero:
                edge(cursor + v, slot)
            for j in range(g):
                choice = 0 if bad_checks else (len(zero) >> j) & 1
                edge(cursor + v, w[ell + 2 * j + choice])
            for i, selector in enumerate(selectors):
                if (word >> (a + i * q + v)) & 1:
                    edge(cursor + v, selector)
        assert cursor + q <= m
    return tuple(rows)


def total(rows):
    """Independent count by deleting a vertex or taking its neighbourhood."""

    @lru_cache(None)
    def visit(s):
        if not s:
            return 1
        v = min(indices(s), key=lambda i: (rows[i] & s).bit_count())
        if (rows[v] & s).bit_count() == s.bit_count() - 1:
            return 1 << s.bit_count()
        return visit(s ^ (1 << v)) + visit(s & rows[v])

    return visit((1 << len(rows)) - 1)


def plan(m, g, t0):
    """Add consecutive blocks. Include the low g positions."""
    assert m >= g and t0 >= 2 and g >= 1
    a = g
    blocks = [(j, 0, 1, 0) for j in range(g)]
    while m - a >= 2 * g * (t0 + 2):
        remaining = m - a
        ell = (remaining // (t0 + 2)).bit_length() - 1
        q = 1 << ell
        t = remaining // q - 2
        assert t0 <= t < 2 * t0 + 2
        blocks.append((a, ell, t, g))
        a += q * t
        assert 2 * q <= m - a < 3 * q
    assert validate(m, blocks) == a
    return blocks
