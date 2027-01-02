"""Check the moment comparison and the disjoint pair construction in Paper 2.

Only rational operations are used. Run with python3 -IB pattern_moments.py.
"""
from collections import Counter
from fractions import Fraction
from functools import cache
from itertools import combinations, product
from math import comb, factorial, perm, prod

if not __debug__:
    raise RuntimeError("Enable assertions")


def partitions(items):
    """Return labelled set partitions with blocks ordered by first element."""
    if not items:
        yield ()
        return
    head, *rest = items
    for partition in partitions(tuple(rest)):
        yield ((head,), *partition)
        for i, block in enumerate(partition):
            yield ((head, *block), *partition[:i], *partition[i+1:])


@cache
def sizes(length):
    return Counter(tuple(sorted(map(len, blocks))) for blocks in partitions(tuple(range(length))))


def check(length, width, weights):
    # Zero is the first letter. An extra zero-probability letter is allowed.
    law = [Fraction(x, sum(weights)) for x in weights]
    p = max(law)
    ratios = [q / p for q in law]

    @cache
    def normalized(j):
        return sum(q * a ** j for q, a in zip(law, ratios, strict=True))

    @cache
    def moment(slots, exponent):
        if not slots:
            return Fraction(exponent == 0)
        # Independent uniform multiplier with j-th moment 1/(j+1).
        return sum(
            comb(exponent, j) * normalized(j) ** width / (j+1)
            * moment(slots-1, exponent-j)
            for j in range(exponent+1)
        )

    ordinary = 0
    distinguished = 0
    zero_cases = 0
    for loss in range(1, length):
        slots = length - loss
        for z in range(loss+1):
            k = loss - z
            if z and law[0] == 0:
                zero_cases += 1
                continue
            # Ordinary patterns with z zero rows and all remaining multipliers 1.
            zero = comb(length, z) * law[0] ** (z * width)
            total = Fraction(0)
            marks = Counter()
            for profile, count in sizes(length-z).items():
                if len(profile) != slots:
                    continue
                weight = zero * count * prod(
                    sum(q ** size for q in law) ** width for size in profile
                )
                total += weight
                for size in profile:
                    if size > 1:
                        marks[k-(size-1)] += weight
            computed = zero * p ** (k*width) * Fraction(
                factorial(length-z), factorial(slots) * factorial(k),
            ) * moment(slots, k)
            assert total == computed
            if k == 0:
                assert total == zero
                continue
            base = zero * comb(length-z, k+1) * p ** ((k+1) * width)
            v = total / base
            assert v >= (normalized(k) / p) ** width >= 1
            assert v == Fraction(k+1, slots) * moment(slots, k) / p ** width
            ordinary += 1
            for r in range(k):
                other = moment(slots-1, r)
                marked = (normalized(k-r) / p) ** width * comb(k+1, r) * other
                assert base * marked == marks[r]
                assert marked <= (1 if 2*r < k else slots) * v
                assert other ** k <= moment(slots, k) ** r
                assert (other / v) ** k <= slots ** k * p ** (width*r)
                distinguished += 1
    return ordinary, distinguished, zero_cases


def matchings(items):
    if not items:
        yield ()
        return
    i, *rest = items
    for j in rest:
        for tail in matchings(tuple(a for a in rest if a != j)):
            yield ((i, j), *tail)


def complementary_pairs():
    # Square of order 6, loss 3. Two rows of ones and two pairs.
    # A nonconstant bit row gives an independent direction modulo ones.
    # Two such directions agree exactly for equal or complementary words.
    n = 6
    full = 2**n - 1
    seen = set()
    bad = 0
    placements = 0
    for ones in combinations(range(n), 2):
        rest = tuple(i for i in range(n) if i not in ones)
        for pairs in matchings(rest):
            placements += 1
            for a, b in product(range(2**n), repeat=2):
                if a in (0, full) or b in (0, full, a, full ^ a):
                    bad += 4
                    continue
                for x, y in product((0, full), repeat=2):
                    rows = [full] * n
                    for (i, j), u, v in zip(pairs, (a, b), (x, y), strict=True):
                        rows[i], rows[j] = u, u ^ v
                    table = sum(word << (n * i) for i, word in enumerate(rows))
                    assert table not in seen
                    seen.add(table)
    assert placements == comb(6, 2) * perm(4, 4) // (2**2 * factorial(2))
    assert len(seen) == placements * 4 * 62 * 60
    assert len(seen) + bad == placements * 4 * 64**2
    print(placements, "placements,", len(seen), "distinct rank-three witnesses,", bad, "rank failures")


def main():
    laws = [
        (1, 1), (1, 3), (3, 1), (1, 1, 1), (0, 3, 4),
        (0, 4, 0, 5), (4, 99, 97), (1, 1000, 999, 0),
    ]
    assert [sum(sizes(i).values()) for i in range(10)] == [
        1, 1, 2, 5, 15, 52, 203, 877, 4140, 21147,
    ]
    rows = [
        check(m, n, weights)
        for m in range(2, 10)
        for n in (m, m+3)
        for weights in laws
    ]
    triplets = [sum(col) for col in zip(*rows, strict=True)]
    print(len(rows), "settings,", triplets[0], "ordinary,", triplets[1],
          "distinguished,", triplets[2], "zero-weight cases")
    complementary_pairs()
    print("PASS")


if __name__ == "__main__":
    main()
