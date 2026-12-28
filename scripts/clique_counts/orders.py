"""Build orders with a prescribed number of antichains as in Appendix A of the
paper on clique counts, and count their antichains again.

A set of core points is an integer whose bit i - 1 stands for the core point i.
A level is a list of such sets, one for each of its points: the core points that
this point sees. A side of the core is a list of levels, the farthest first. A
frame is a triple (kappa, positive side, negative side), and kappa is the number
of core points.

antichains() reads only the relation between the points. It knows nothing about
cores, levels or blocks. The program stops with an error if a check fails.
"""

from itertools import product
from json import loads
from pathlib import Path
from random import Random

from order_ranges import Plan, fitted


# Section A.1: the order that belongs to a frame, and two ways to count


def relation(frame):
    """Return for each point the set of the points above it, as an integer."""
    kappa, positive, negative = frame
    further = []
    for sign, side in (1, positive), (-1, negative):
        for i, level in enumerate(side):
            further += [(sign * (len(side) - i), seen) for seen in level]
    above = [0] * (kappa + len(further))
    for x, (level, seen) in enumerate(further, kappa):
        for y, (other, _) in enumerate(further, kappa):
            if level < other:
                above[x] |= 1 << y
        for c in range(kappa):
            if not seen >> c & 1:
                if level > 0:
                    above[c] |= 1 << x
                else:
                    above[x] |= 1 << c
    return above


def antichains(above):
    """Check that the relation is an order and count its antichains."""
    points = range(len(above))
    comparable = list(above)
    for x in points:
        assert not above[x] >> x & 1
        for y in points:
            if above[x] >> y & 1:
                assert not above[y] & ~above[x]
                comparable[y] |= 1 << x
    # Take a large antichain A. An antichain consists of an antichain S outside A
    # and of any points of A that are incomparable to all of S. Run through all S.
    A = 0
    for x in sorted(points, key=lambda x: comparable[x].bit_count()):
        if not comparable[x] & A:
            A |= 1 << x
    total = 0
    stack = [((1 << len(above)) - 1 & ~A, A)]
    while stack:
        rest, free = stack.pop()
        total += 1 << free.bit_count()
        while rest:
            x = rest.bit_length() - 1
            rest ^= 1 << x
            stack.append((rest & ~comparable[x], free & ~comparable[x]))
    return total


def meeting(level):
    """The number of antichains that meet a level, by Lemma A.1."""
    seen = [-1]
    for x in level:
        seen += [common & x for common in seen]
    return sum(1 << common.bit_count() for common in seen[1:])


def gamma(frame):
    kappa, positive, negative = frame
    return 2**kappa + sum(map(meeting, positive + negative))


# Section A.3: one block


def address(r, ell, g):
    positions = [i for i in range(1, ell) if not r >> i & 1]
    checks = [("check", j, len(positions) >> j & 1) for j in range(g)]
    return [("parity", r & 1)] + [("position", i) for i in positions] + checks


def block(h, ell, t, g, data):
    """Return the level of a block. The bit c_(i r) is data[t * r + i]."""
    weight = {("parity", 0): 3 * t, ("parity", 1): 2 * t}
    weight |= {("position", i): t * 2**i for i in range(1, ell)}
    weight |= {("check", j, v): 2 * t for j in range(g) for v in (0, 1)}
    selectors = [("selector", j) for j in range(2 * t)]
    P = list(weight)
    seen = dict.fromkeys(P + selectors, 0)
    core = 0

    def group(size, points):
        """The next core points and the points of the block that see them."""
        nonlocal core
        for x in points:
            seen[x] |= ((1 << size) - 1) << core
        core += size

    group(h, seen)
    for j in range(1, 2 * t):
        group(1, P + selectors[j:])
    for p in P:
        group(weight[p], [x for x in seen if x != p])
    for r in range(2**ell):
        group(1, address(r, ell, g) + [selectors[2 * i + data[t * r + i]] for i in range(t)])
    assert core == h + (t + 1) * 2**ell + t * (4 * g + 5) - 1
    assert len(seen) == ell + 1 + 2 * g + 2 * t
    return list(seen.values())


# Section A.4: plans


def unit(plan, k, data):
    """Return the levels of the unit k, the farthest first. The bit for place p is data[p]."""
    if k == 0:
        return [[2 ** (j + data[j]) - 1] for j in range(plan.a[1])]
    return [block(plan.h[k], *plan.blocks[k - 1], data[plan.a[k] : plan.a[k + 1]])]


def sides(units):
    """Units with even k lie on the positive side, and larger k are nearer."""
    return [level for unit in units[0::2] for level in unit], [level for unit in units[1::2] for level in unit]


def order(n, y, plan):
    """Return a frame with n points and y antichains, as in the proof of Proposition A.7."""
    z = y.bit_length() - 1
    kappa = z - 2
    K = len(plan.blocks)
    # Choose the data one place after the other, from the lowest on.
    data = [0] * plan.b
    units = [unit(plan, k, data) for k in range(K + 1)]
    counts = [sum(map(meeting, levels)) for levels in units]
    for k in range(K + 1):
        for p in range(0 if k == 0 else plan.a[k], plan.a[k + 1]):
            if y - 2**kappa - sum(counts) >> p & 1:
                data[p] = 1
                counts[k] = sum(map(meeting, unit(plan, k, data)))
                assert (y - 2**kappa - sum(counts)) % 2 ** (p + 1) == 0
        units[k] = unit(plan, k, data)
    assert plan.top <= kappa and sum(counts) <= 2**kappa
    # Lemma A.2: write the difference as a sum of powers of two.
    difference = y - 2**kappa - sum(counts)
    number = n - kappa - plan.X
    exponents = [kappa] * (difference >> kappa) + [i for i in range(kappa) if difference >> i & 1]
    assert min(exponents) >= plan.b and len(exponents) <= number
    while len(exponents) < number:
        largest = max(exponents)
        assert largest > plan.b
        exponents.remove(largest)
        exponents += [largest - 1] * 2
    # The new points are nearer than the old ones of the side without the unit K.
    frame = kappa, *sides(units)
    frame[2 if K % 2 == 0 else 1].extend([2**i - 1] for i in sorted(exponents))
    return frame


# Section A.2: small targets


def small(n, y):
    """Return a relation on n points with y antichains, as in the proof of Proposition A.3."""
    if y == 1:
        return []
    if y % 2 == 0 and n <= y // 2:
        return small(n - 1, y // 2) + [0]
    return [above | 1 << (n - 1) for above in small(n - 1, y - 1)] + [0]


# The checks


def bits(number, length):
    return [number >> i & 1 for i in range(length)]


def check_example():
    """The example of section A.3."""
    counts = []
    for data in ([0, 0], [1, 0], [0, 1], [1, 1]):
        frame = 8, [block(0, 1, 1, 0, data)], []
        counts.append(antichains(relation(frame)))
        assert gamma(frame) == counts[-1]
    print("the example of A.3, 12 points:", *counts)
    assert counts == [594, 598, 602, 702]
    parity0, parity1, selector0, selector1 = block(0, 1, 1, 0, [0, 0])
    table = [
        [(p & j).bit_count() for p in (255, parity0, parity1, parity0 & parity1)]
        for j in (255, selector0, selector1, selector0 & selector1)
    ]
    assert table == [[8, 4, 5, 1], [7, 3, 4, 0], [6, 3, 4, 1], [5, 2, 3, 0]]


def check_blocks(random):
    """Lemma A.5 for all data of some small blocks."""
    blocks = [(0, 1, 1, 0), (3, 1, 1, 0), (0, 1, 2, 0), (1, 1, 3, 0), (0, 1, 4, 0)]
    blocks += [(2, 2, 1, 1), (0, 2, 2, 1), (1, 2, 2, 2), (0, 3, 1, 2), (0, 3, 1, 3)]
    for h, ell, t, g in blocks:
        a, length = h + t * (2 * g + 3) - 1, t * 2**ell
        count = [meeting(block(h, ell, t, g, bits(word, length))) for word in range(2**length)]
        for word, p in product(range(2**length), range(length)):
            if not word >> p & 1:
                assert (count[word | 1 << p] - count[word]) % 2 ** (a + p + 1) == 2 ** (a + p)
        assert len({c % 2 ** (a + length) for c in count}) == 2**length
        for word in random.sample(range(2**length), 2):
            frame = a + length + 2**ell + t * (2 * g + 2), [], [block(h, ell, t, g, bits(word, length))]
            assert antichains(relation(frame)) == gamma(frame)
    print("Lemma A.5 for all data of the blocks (h, ell, t, g) =", *blocks)


def check_plans(random):
    """Plans with two and three blocks and random data."""
    cases = [(8, [(1, 3, 0), (3, 1, 2)]), (9, [(2, 2, 1), (4, 1, 2)]), (8, [(1, 3, 0), (4, 1, 2), (5, 1, 3)])]
    for a0, blocks in cases:
        plan = Plan(a0, blocks)
        for _ in range(3):
            data = [random.randrange(2) for _ in range(plan.b)]
            units = [unit(plan, k, data) for k in range(len(blocks) + 1)]
            frame = plan.top, *sides(units)
            above = relation(frame)
            count = antichains(above)
            assert len(above) == plan.top + plan.X and count == gamma(frame) <= 2**plan.top + plan.U
            for k in range(len(blocks) + 1):
                for p in range(0 if k == 0 else plan.a[k], plan.a[k + 1]):
                    old = sum(map(meeting, unit(plan, k, data[:p] + [0] + data[p + 1 :])))
                    new = sum(map(meeting, unit(plan, k, data[:p] + [1] + data[p + 1 :])))
                    assert (new - old) % 2 ** (p + 1) == 2**p
        print(f"plan with a_0 = {a0} and blocks {blocks}: {plan.top + plan.X} points, places 0 to {plan.b - 1}")


def check_targets(random):
    """Propositions A.3 and A.7 for small numbers."""
    pairs = 0
    for y in range(2, 101):
        for n in range(y.bit_length() + y.bit_count() - 2, y):
            above = small(n, y)
            assert len(above) == n and antichains(above) == y
            pairs += 1
    print(f"Proposition A.3 for y <= 100: {pairs} orders")
    plan = Plan(2, [(1, 1, 0)])
    z = 11
    most = max(sum(sum(map(meeting, unit(plan, k, bits(word, 4)))) for k in (0, 1)) for word in range(16))
    assert plan.top <= z - 2 and most <= 2 ** (z - 2)
    least, greatest = 2 * z + plan.X - plan.b + 3, z - 2 + plan.X + 2 ** (z - 1 - plan.b)
    for y in range(2**z, 2 ** (z + 1)):
        for n in (least, random.randint(least, greatest), greatest):
            above = relation(order(n, y, plan))
            assert len(above) == n and antichains(above) == y
    print(f"Proposition A.7 for one plan: all y from {2**z} to {2 ** (z + 1) - 1} on {least} to {greatest} points")


def check_large(n, y, name):
    """A complete order. The plan is from the list for Theorem 11.5."""
    z = y.bit_length() - 1
    data = loads(Path(__file__).with_name("order_ranges.json").read_text())
    plan = next(fitted(blocks) for first, last, blocks in data["plans"] if first <= z <= last)
    assert plan.certificate(n, z)
    above = relation(order(n, y, plan))
    assert len(above) == n and antichains(above) == y
    print(f"an order on {n} points with {name} antichains, blocks {plan.blocks}")


if __name__ == "__main__":
    random = Random(2026)
    check_example()
    check_blocks(random)
    check_plans(random)
    check_targets(random)
    check_large(515, 10**116 + 2026, "10^116 + 2026")
    print("all checks passed")
