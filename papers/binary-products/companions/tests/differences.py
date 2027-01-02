"""Mixed differences, Fourier energy and congruence fibres for finite tables."""
from collections import Counter
from itertools import product
from random import Random

from .polar import dot
from .sections import rank


def mixed(q):
    total = bad = 0
    for u, v, c in product(range(q), repeat=3):
        def alternating(s):
            return (s + u + v + c) % q - (s + u) % q - (s + v) % q + s

        # Constancy modulo q^2, not necessarily constancy in the integers.
        initial = alternating(0) % (q*q)
        flat = all(alternating(s) % (q*q) == initial for s in range(1, q))
        ordinary = (not c and not (u and v))
        if flat != ordinary:
            assert q == 2 and (u, v, c) == (1, 1, 0)
            bad += 1
        total += 1
    assert bad == int(q == 2)
    return total


def diff(u, v, q):
    return tuple((a - b) % q for a, b in zip(u, v, strict=True))


def reduce_mod(u, q):
    return tuple(a % q for a in u)


def fourier(q, x, y):
    # Coefficients of the fourth moment as a group-ring expression, in
    # two different orders. No floating-point character evaluations.
    cx = Counter(diff(x1, x0, q) for x1, x0 in product(x, repeat=2))
    cy = Counter(diff(y1, y0, q) for y1, y0 in product(y, repeat=2))
    lhs = Counter()
    for dx, a in cx.items():
        for dy, b in cy.items():
            lhs[dot(dx, dy) % q] += a*b
    rhs = Counter(
        (dot(x1, y1) - dot(x1, y0) - dot(x0, y1) + dot(x0, y0)) % q
        for x1, x0, y1, y0 in product(x, x, y, y)
    )
    assert lhs == rhs
    return lhs.total()


def shifts(q, x, y):
    def records(words):
        for a, b in product(words, repeat=2):
            z = diff(b, a, q)
            excess = tuple((j-i-k)//q for i, j, k in zip(a, b, z, strict=True))
            yield z, excess, a, b
    left, right = list(records(x)), list(records(y))
    cells = {}
    for z, ex, a, b in left:
        for w, ey, f, g in right:
            v, u, c = dot(a, w) % q, dot(z, f) % q, dot(z, w) % q
            key = z, w, u, v, dot(ex, w) % q, dot(z, ey) % q
            s = dot(a, f)
            value = dot(b, g) - dot(b, f) - dot(a, g) + s
            assert value == (s+u+v+c) % q - (s+u) % q - (s+v) % q + s
            assert (value-dot(z, w)-q*(dot(ex, w)+dot(z, ey))) % (q*q) == 0
            cells.setdefault(key, set()).add(s)
    for (z, w, u, v, _, _), letters in cells.items():
        if dot(z, w) % q or (u and v):
            assert len(letters) < q
    return len(cells)


def subgroups(q, x, y, rng):
    # Test the orthogonality counts for genuinely composite groups.
    group = list(product(range(q), repeat=len(x[0])))
    dirs = rng.sample(group, rng.randrange(1, 4))
    perp = [v for v in group if not any(dot(v, w) % q for w in dirs)]
    span = [v for v in group if not any(dot(v, w) % q for w in perp)]
    assert len(perp)*len(span) == len(group)
    for side in (x, y):
        by_coset = Counter(tuple(dot(a, w) % q for w in dirs) for a in side)
        count = sum(n*n for n in by_coset.values())
        assert count == sum(diff(a, b, q) in perp for a, b in product(side, repeat=2))
    for d in range(2, q):
        if q % d:
            continue
        k = q // d
        for side, other in ((x, y), (y, x)):
            for z in {reduce_mod(a, d) for a in side}:
                members = [a for a in side if reduce_mod(a, d) == z]
                assert len(members) <= k**rank(members)
                assert all(len({dot(a, b) for a in members}) <= k for b in other)


def cases(q, rng):
    for _ in range(12):
        # Start with rows split between the two reading rules. Give them
        # random integral shears on both sides without changing the table.
        cols = list(product(range(q), repeat=2))
        x = [(i, j, k) for i, j in [(0, 0), (0, 1), (1, 0)] for k in range(q)]
        y = [(i, j, 0) for i, j in cols] + [(0, 0, 1)]
        x = rng.sample(x, min(8, len(x)))
        y = rng.sample(y, min(8, len(y)))
        for _ in range(6):
            i, j = rng.sample(range(3), 2)
            t = rng.randrange(-2*q, 2*q+1)
            x = [tuple(a[l]+(t*a[i] if l == j else 0) for l in range(3)) for a in x]
            y = [tuple(b[l]-(t*b[j] if l == i else 0) for l in range(3)) for b in y]
        assert all(0 <= dot(a, b) < q for a in x for b in y)
        subgroups(q, x, y, rng)
        yield fourier(q, x, y), shifts(q, x, y)


if __name__ == "__main__":
    print("Mixed shift triples up to modulus 40", sum(mixed(q) for q in range(2, 41)))
    rng = Random(384)
    for q in range(3, 11):
        checks = list(cases(q, rng))
        print("q", q, "quadruples", sum(a for a, _ in checks), "cells", sum(b for _, b in checks))
