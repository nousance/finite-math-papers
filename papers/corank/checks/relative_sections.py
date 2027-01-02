"""Independent finite checks for the relative expansion of sign sections in Paper 1.

Use exact integer counts, with one sign vector per antipodal pair for projections.
A dimension-r plane is heavy if it contains strictly more than 2^(r-1) vertices.
"""
from collections import Counter
from functools import cache
from itertools import combinations, product
from math import comb, factorial, gcd, prod


if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


@cache
def partitions(m, j):
    if not 0 <= j <= m:
        return 0
    if not m:
        return 1
    return partitions(m - 1, j - 1) + j * partitions(m - 1, j)


def cores(m):
    """Number of variables, number of equations, allowed words, multiplicity."""
    yield 0, 0, 1, 1
    for s in (4, 6, 8):
        yield s, 1, comb(s, s // 2), 2 ** (s - 1)
    yield 8, 2, 36, 35 * 64
    yield 7, 2, 18, 70 * 64
    for pairs in range(3, m // 2 + 1):
        yield (
            2 * pairs, pairs - 1, 2 ** pairs + 2,
            2 ** (pairs - 1) * factorial(2 * pairs) // factorial(pairs),
        )


def predicted(m, r):
    result = Counter()
    for s, defect, allowed, systems in cores(m):
        reps = r + defect
        if s <= reps <= m:
            size = allowed * 2 ** (reps - s)
            result[size] += partitions(m, reps) * 2 ** (m - reps) * comb(reps, s) * systems
    return result


def dot(x, y):
    return sum(a * b for a, b in zip(x, y, strict=True))


def sections(m):
    """Enumerate all cube-spanned subspaces without restrictions on coefficients."""
    cube = [(1, *v) for v in product((-1, 1), repeat=m - 1)]
    layer = {0: ()}
    for r in range(1, m):
        following = {}
        for mask, basis in layer.items():
            for i, x in enumerate(cube):
                if mask >> i & 1:
                    continue
                residual = x
                for y in basis:
                    q, z = dot(y, y), dot(y, residual)
                    residual = tuple(q * a - z * b for a, b in zip(residual, y, strict=True))
                common = gcd(*residual)
                extended = (*basis, tuple(a // common for a in residual))
                norms = [dot(y, y) for y in extended]
                denom = prod(norms)
                weights = [denom // d for d in norms]
                # Equality of lengths before and after orthogonal projection.
                def inside(point):
                    return sum(
                        t * dot(v, point) ** 2
                        for t, v in zip(weights, extended, strict=True)
                    ) == m * denom

                # Each possible extension has a first newly contained vertex.
                if any(not (mask >> j & 1) and inside(cube[j]) for j in range(i)):
                    continue
                add = sum(
                    1 << j for j in range(i + 1, len(cube))
                    if not (mask >> j & 1) and inside(cube[j])
                )
                following[mask | (1 << i) | add] = extended
        layer = following
        yield r, Counter(
            2 * v.bit_count() for v in layer if 4 * v.bit_count() > 2 ** r
        )


def expressions(r, seen, cube):
    """All odd signed sums on the free coordinates used so far, with multiplicity."""
    counts = Counter()
    for length in range(1, seen + 1, 2):
        for support in combinations(range(seen), length):
            for signs in product((-1, 1), repeat=length - 1):
                terms = tuple(zip(support, (*signs, 1), strict=True))
                mask = sum(
                    1 << i for i, x in enumerate(cube)
                    if abs(sum(s * x[j] for j, s in terms)) == 1
                )
                if 4 * mask.bit_count() > 2 ** r:
                    counts[mask] += 2  # Reverse every sign in the output.
    return counts


def graphs(r, limit):
    """Count all possible systems without assuming any of the listed core types.

    A new independent coordinate fixes the next free variable. Every other
    coordinate is an odd signed sum of earlier free variables, by the
    single-equation bound. The intersection mask records accepted inputs.
    """
    cube = [(1, *x) for x in product((-1, 1), repeat=r - 1)]
    forms = [expressions(r, seen, cube) for seen in range(r + 1)]
    layer = Counter({(0, (1 << len(cube)) - 1): 1})
    for m in range(1, limit + 1):
        following = Counter()
        for (seen, valid), count in layer.items():
            if seen < r:
                following[seen + 1, valid] += count
            if seen + limit - m < r:
                continue
            for test, multiplicity in forms[seen].items():
                mask = valid & test
                if 4 * mask.bit_count() > 2 ** r:
                    following[seen, mask] += count * multiplicity
        layer = following
        if m > r:
            result = Counter()
            for (seen, mask), count in layer.items():
                if seen == r:
                    result[2 * mask.bit_count()] += count
            yield m, result


def main():
    flat_cases = graph_cases = 0
    for m in range(2, 7):
        for r, actual in sections(m):
            assert actual == predicted(m, r), (m, r, actual)
            flat_cases += 1
    for r in range(1, 9):
        for m, actual in graphs(r, 9):
            assert actual == predicted(m, r), (m, r, actual)
            graph_cases += 1
    # Both a six-term relation and three equal pair sums give fraction 5/8.
    assert predicted(6, 4)[10] == 480
    assert predicted(6, 5)[20] == 32
    assert (flat_cases, graph_cases) == (15, 36)
    print(f"Passed {flat_cases} direct span counts and {graph_cases} signed graph counts.")


if __name__ == "__main__":
    main()
