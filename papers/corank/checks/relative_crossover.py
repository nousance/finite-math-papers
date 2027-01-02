"""Exact coefficients at the half-mass cutoff in Paper 1.

The half sections are classified in Paper 4, Proposition 12. All values
computed here concern terms of the expansion, not the unknown finite-size
error bound. Use Python 3.11 or later, with assertions enabled.
"""

from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, permutations, product
from math import comb, floor, isqrt, log, log1p, prod

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


# defect, labels, multiplicity on that fixed set of labels
HALF = (
    (1, 5, 80),
    (2, 6, 1440),
    (3, 7, 13440),
    (4, 8, 26880),
    (2, 8, 26880),
    (3, 8, 161280),
)


@cache
def no_singletons(size, count):
    """Count partitions into count blocks, each of size at least two."""
    if count == 0:
        return int(size == 0)
    if size < 2 * count:
        return 0
    return (
        count * no_singletons(size - 1, count)
        + (size - 1) * no_singletons(size - 2, count - 1)
    )


@cache
def near(m, k):
    """S(m, m-k), including at huge m and modest k."""
    if k == 0:
        return 1
    if k < 0 or k >= m:
        return 0
    return sum(
        comb(m, size) * no_singletons(size, size - k)
        for size in range(k + 1, min(m, 2 * k) + 1)
    )


def split_count(m, k):
    """Partition sum with one factor 2^b − 1 per block of size b.

    A block consists of a nonempty marked subset and zero or more
    unmarked points. Assign the latter after partitioning marked points.
    """
    return sum(
        comb(m, i) * near(m - i, k - i) * (m - k) ** i
        for i in range(k + 1)
    )


def gains(m, k):
    """Missed planes in units of one rank-r prescription, before normalization."""
    r = m - k
    return sum(
        count * comb(r + d, labels) * near(m, k - d) * 2 ** (k - d)
        for d, labels, count in HALF if d <= k
    )


def coefficient(m, k, gap, tail):
    """Exact coefficient of 2^(-(k+1)n) in target minus the strict sum."""
    if not 1 <= k < m or gap < 0:
        raise ValueError("Require 1 ≤ k < m, gap ≥ 0")
    lower = near(m, k + 1)
    lost = split_count(m, k + 1) - lower - 2 * int(tail) * lower
    signed = gains(m, k) - 2 ** k * lost
    opposite = 2 ** (2 * k + 2) * near(m + 1, k + 1) if gap == 1 else 0
    return (1 + (gap == 0)) * signed + opposite


@cache
def recursive(m, k, weighted):
    """Independent direct recursion on the block containing the first point."""
    if k == 0:
        return 1
    if k >= m:
        return 0
    return sum(
        comb(m - 1, b - 1) * (2 ** b - 1 if weighted else 1)
        * recursive(m - b, k - b + 1, weighted)
        for b in range(1, k + 2)
    )


def profiles():
    for m in range(1, 51):
        for k in range(m):
            assert near(m, k) == recursive(m, k, False)
            assert split_count(m, k) == recursive(m, k, True)
    # Recover Paper 4's sixth term by a calculation using all the
    # missing-plane, repeated-plane and lower-rank contributions.
    for m in range(3, 81):
        for e in (0, 1):
            expected = (
                53760 * comb(m, 8) + 6720 * comb(m, 7)
                + (4560 + 240 * e) * comb(m, 6)
                - (1600 - 160 * e) * comb(m, 5)
                - (112 - 16 * e) * comb(m, 4)
            )
            assert coefficient(m, 2, 0, e) == expected
        for k in range(1, min(m, 8)):
            for e in (0, 1):
                one = coefficient(m, k, 2, e)
                assert coefficient(m, k, 0, e) == 2 * one
                extra = coefficient(m, k, 1, e) - one
                assert extra == 2 ** (2 * k + 2) * (
                    (m - k) * near(m, k) + near(m, k + 1)
                )
    print("1,275 ordinary and weighted partition pairs and 156 sixth terms verified.")


def signs(d):
    return product((-1, 1), repeat=d)


def forms():
    """Solve two equations with a fixed free basis of size six."""
    for size in (3, 5):
        for support in combinations(range(6), size):
            for tail in signs(size - 1):
                a = [0] * 6
                for i, x in zip(support, (1, *tail), strict=True):
                    a[i] = x
                mask = sum(
                    1 << i for i, word in enumerate(signs(6))
                    if abs(sum(x * y for x, y in zip(a, word, strict=True))) == 1
                )
                yield a, mask


def exceptional():
    counts = Counter()
    for (a, x), (b, y) in combinations(forms(), 2):
        cols = [*zip(a, b, strict=True), (1, 0), (0, 1)]
        if (x & y).bit_count() != 32 or (0, 0) in cols:
            continue
        bases = sum(u * z != v * w for (u, v), (w, z) in combinations(cols, 2))
        counts[bases] += 1
    assert counts == {20: 2400}
    # Order the two outputs and choose their signs and positions.
    assert sum(Fraction(8 * comb(8, 2) * n, b) for b, n in counts.items()) == 26880
    print("Recovered the 26,880 exceptional eight-coordinate planes.")


def block_shapes(n, maximum):
    if not n:
        yield ()
    for b in range(1, min(n, maximum) + 1):
        for rest in block_shapes(n - b, b):
            yield (b, *rest)


def quotient():
    count = 0
    for n in range(2, 11):
        for shape in block_shapes(n, n):
            lines = set()
            for w in signs(n):
                differences, start = [], 0
                for b in shape:
                    differences.extend(x - w[start] for x in w[start + 1:start + b])
                    start += b
                if any(differences):
                    lines.add(min(tuple(differences), tuple(-x for x in differences)))
            assert 2 * len(lines) == prod(2 ** b - 1 for b in shape) - 1
            count += 1
    assert count == 137
    print("All 137 block shapes through size 10 have the prescribed extension count.")


def marked_chains():
    """Unmark every four-sum with a specified cancelling pair.

    A top basis omits one coordinate. Allowed ordered centres have size
    two or three and contain a pair that cancels at the lower level.
    """
    labels = range(4)
    contributions = Counter()
    for size in (2, 3):
        for coeffs in signs(2):
            for i, j in combinations(range(size), 2):
                for perm in permutations(labels):
                    for output in (-1, 1):
                        normal = [0] * 4
                        for index, value in zip(perm, (1, *coeffs, output), strict=True):
                            normal[index] = value
                        normalized = tuple(c * normal[0] for c in normal)
                        pair = {perm[i], perm[j]}
                        split = min(tuple(sorted(pair)), tuple(sorted(set(labels) - pair)))
                        # Four bases and eight ordered centres on each basis.
                        contributions[normalized, split] += Fraction(1, 4 * 8)
    assert len(contributions) == 24 and set(contributions.values()) == {1}
    print("All 24 labelled chains have total weight one after removing the marks.")


def adjacent():
    """Check the adjacent comparison for B(j) at both integers by each crossing."""
    def threshold(j):
        return (log(2) - log1p(1 / j)) / -log1p(-1 / j ** 2)

    for j in range(3, 152):
        x = threshold(j)
        assert x < threshold(j + 1)
        for m in (floor(x), floor(x) + 1):
            delta = j ** (2 * m - 1) - 2 * (j - 1) ** m * (j + 1) ** (m - 1)
            assert delta and (delta > 0) == (m > x)
    print("298 adjacent comparisons for the worst-error profile verified.")


def brackets():
    """Find sign-changing neighbours. No monotonicity at finite k is assumed."""
    for k in (16, 24, 32, 48, 64):
        scale = isqrt(9 * 3 ** k // (4 * k * (k - 1) * (k + 1)))
        for gap in (0, 1, 2):
            for tail in (False, True):
                lo, hi = max(2 * k, scale // 2), 2 * scale
                assert coefficient(lo, k, gap, tail) < 0 <= coefficient(hi, k, gap, tail)
                while hi - lo > 1:
                    mid = (lo + hi) // 2
                    if coefficient(mid, k, gap, tail) < 0:
                        lo = mid
                    else:
                        hi = mid
                assert coefficient(lo, k, gap, tail) < 0 <= coefficient(hi, k, gap, tail)
                print(f"k={k} gap={gap} tail={int(tail)} sign changes at {lo} to {hi}")
                near.cache_clear()


if __name__ == "__main__":
    profiles()
    exceptional()
    quotient()
    marked_chains()
    adjacent()
    brackets()
