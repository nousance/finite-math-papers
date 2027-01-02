"""Check core weights, spanning and chains on four coordinates. Run with python3 -IB core_weights.py."""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import prod

if not __debug__:
    raise RuntimeError("Assertions must be enabled")


def cube(n):
    return tuple(product((-1, 1), repeat=n))


def project(v, indices):
    return tuple(v[i] for i in indices)


@cache
def rank(rows):
    # Fraction-free elimination. Only the number of pivots matters.
    if not rows:
        return 0
    pivot, *rest = rows
    for i, a in enumerate(pivot):
        if a:
            return 1 + rank(tuple(
                tuple(a * x - row[i] * y for x, y in zip(row, pivot))
                for row in rest
            ))
    return rank(tuple(rest))


@cache
def span(generators):
    """Canonical key for a sign-generated space = its entire cube section."""
    rows = tuple(generators)
    return frozenset(v for v in cube(len(rows[0])) if rank(rows + (v,)) == rank(rows))


def dimension(space):
    return rank(tuple(space))


@cache
def restricted(space, indices):
    return rank(tuple(project(v, indices) for v in space))


def cores(space):
    # Represent coordinate lines by the first label on each, up to sign.
    lines = []
    for i in range(4):
        if all(restricted(space, (i, j)) == 2 for j in lines):
            lines.append(i)
    for size in range(dimension(space) + 1):
        for core in combinations(lines, size):
            if restricted(space, core) != size:
                continue
            anchors = []
            for i in lines:
                if restricted(space, core + (i,)) == size:
                    continue
                if all(restricted(space, core + (i, j)) == size + 2 for j in anchors):
                    anchors.append(i)
            if size + len(anchors) == dimension(space):
                yield core, tuple(anchors)


def lift_counts(space, core, anchors):
    # Distinct quotient directions should give a Cartesian product in each fiber.
    g = {}
    for z in cube(len(core)):
        fiber = [v for v in space if project(v, core) == z]
        g[z] = int(bool(fiber)) * prod(len({v[i] for v in fiber}) for i in anchors)
        assert g[z] == len(fiber)
    return g


def spanning_counts(g):
    states = Counter({frozenset(): 1})
    for _ in range(4):
        following = Counter()
        for state, count in states.items():
            for z, lifts in g.items():
                if lifts:
                    following[span(state | {z})] += count * lifts
        states = following
        yield states[frozenset(g)]


def chains(start, listed, f):
    """Include the zero-edge chain and all strict chains with nonzero product."""
    yield start, Fraction(1)
    for larger in listed:
        if start < larger and f[start, larger]:
            for end, coefficient in chains(larger, listed, f):
                yield end, -f[start, larger] * coefficient


def check_list(listed, f, w, actual):
    b, expansion, error = {}, Counter(), Counter()
    for v in listed:
        b[v] = w[v] - sum(f[u, v] * b[u] for u in b if u < v)
        for end, coefficient in chains(v, listed, f):
            expansion[end] += w[v] * coefficient
    bound = 0
    for u in actual.keys() - b.keys():
        for end, coefficient in chains(u, listed, f):
            if end != u:
                error[end] -= actual[u] * coefficient
                bound += actual[u]
    for v in listed:
        assert b[v] == expansion[v] == actual[v] + error[v]
    discrepancy = sum(abs(b[v] - actual[v]) for v in listed)
    assert discrepancy <= bound
    return discrepancy, bound


def main():
    words = cube(4)
    spaces = sorted({span(frozenset(basis)) for t in range(1, 5)
                     for basis in combinations(words, t)}, key=dimension)
    tests = {v: dict(cores(v)) for v in spaces}
    f, counts = {}, {}
    for v in spaces:
        for u in spaces:
            if u <= v:
                passed = sum(restricted(u, core) == len(core) for core in tests[v])
                f[u, v] = Fraction(passed, len(tests[v]))
        assert f[v, v] == 1
        for core, anchors in tests[v].items():
            counts[v, core] = tuple(spanning_counts(lift_counts(v, core, anchors)))

    plane = frozenset(v for v in words if sum(v[:2]) == sum(v[2:]))
    sub = frozenset(v for v in words if v[:2] == v[2:])
    assert Counter(map(len, tests[plane])) == {2: 6, 3: 4}
    assert f[sub, plane] == Fraction(4, 10)
    assert f[span(frozenset({words[0]})), plane] == 0
    assert (len(spaces), len(f), len(counts)) == (57, 337, 320)
    print(len(spaces), "spaces,", len(f), "incidences,", len(counts), "cores, example 4/10")

    for y in range(1, 5):
        actual = Counter(span(frozenset(array)) for array in product(words, repeat=y))
        assert actual.keys() == {v for v in spaces if dimension(v) <= y}
        w = {}
        for v in spaces:
            direct, passed_by_span = Counter(), Counter()
            for array in product(v, repeat=y):
                u = span(frozenset(array))
                for core in tests[v]:
                    if rank(tuple(project(z, core) for z in array)) == len(core):
                        direct[core] += 1
                        passed_by_span[u] += 1
            for u in actual:
                if u <= v:
                    assert Fraction(passed_by_span[u], actual[u] * len(tests[v])) == f[u, v]
            for core in tests[v]:
                assert direct[core] == counts[v, core][y - 1]
            w[v] = Fraction(sum(direct.values()), len(tests[v]))
            assert w[v] == sum(f[u, v] * actual[u] for u in spaces if u <= v)

        assert check_list(spaces, f, w, actual) == (0, 0)
        partial = [[v for v in spaces if lo <= dimension(v) <= hi]
                   for lo, hi in combinations(range(1, 5), 2) if lo > 1]
        partial.append([v for v in spaces if len(v) == 2 ** dimension(v)])
        partial.append([v for v in spaces if v != sub])
        errors = [check_list(lst, f, w, actual) for lst in partial]
        assert errors[0][0] > 0
        masses = [sum(actual[v] for v in spaces if dimension(v) == t) for t in range(1, 5)]
        assert sum(masses) == 16 ** y
        print(f"4x{y} rank masses {masses}, ranks 2–3 error {errors[0][0]} <= {errors[0][1]}")
    print("PASS")


if __name__ == "__main__":
    main()
