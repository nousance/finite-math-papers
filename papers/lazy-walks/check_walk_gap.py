"""Check the near-equality classification on small affine sign sections.

All computations are integral. No phase grid, floating point, or choice of
a representative p is used for the comparison. See README.md for coverage.
"""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from itertools import chain, permutations, product
from math import factorial, gcd

from walk_gap import classify


def dot(row, word):
    return sum(a * b for a, b in zip(row, word))


def extend(equations, word):
    """Equations for the linear span of the old space and one additional word."""
    values = [dot(row, word) for row in equations]
    i = next(j for j, u in enumerate(values) if u)
    result = []
    for j, row in enumerate(equations):
        if i == j:
            continue
        combined = tuple(values[i] * a - values[j] * b for a, b in zip(row, equations[i]))
        divisor = gcd(*combined)
        result.append(tuple(a // divisor for a in combined))
    return tuple(result)


def directions(n):
    """One binary-generated linear space per coordinate permutation orbit."""
    words = list(product((0, 1), repeat=n))
    indices = {v: i for i, v in enumerate(words)}
    maps = {
        order: [1 << indices[tuple(v[j] for j in order)] for v in words]
        for order in permutations(range(n))
    }
    # Encode each coordinate's counts at each Hamming weight in disjoint
    # fields. Sorting these profiles leaves only permutations within ties.
    profiles = [
        (tuple(i for i in range(n) if v[i]), 1 << ((n + 1) * sum(v)))
        for v in words
    ]

    def canonical(hits):
        colors = [0] * n
        for j in hits:
            slots, weight = profiles[j]
            for i in slots:
                colors[i] += weight
        cells = defaultdict(list)
        for i, c in enumerate(colors):
            cells[c].append(i)
        orders = [permutations(cells[key]) for key in sorted(cells)]
        best, stabilizer = None, 0
        for parts in product(*orders):
            mapping = maps[tuple(chain.from_iterable(parts))]
            mark = sum(mapping[j] for j in hits)
            if best is None or mark < best:
                best, stabilizer = mark, 1
            elif mark == best:
                stabilizer += 1
        return best, factorial(n) // stabilizer

    # Adjoining a word to the span adds precisely those words with a
    # proportional nonzero image in the quotient, as well as the old hits.
    start = tuple(tuple(int(i == j) for j in range(n)) for i in range(n))
    layer = [(start, [0], 1)]
    for _ in range(n + 1):
        seen = set()
        following = []
        for equations, old, orbit_size in layer:
            yield equations, len(old), orbit_size
            if not equations:
                continue
            classes = defaultdict(list)
            for i, word in enumerate(words):
                values = tuple(dot(row, word) for row in equations)
                div = gcd(*values)
                if div:
                    if next(x for x in values if x) < 0:
                        div = -div
                    classes[tuple(x // div for x in values)].append(i)
            for new in classes.values():
                hits = old + new
                mark, size = canonical(hits)
                if mark not in seen:
                    seen.add(mark)
                    following.append((extend(equations, words[new[0]]), hits, size))
        layer = following


# Polynomials in t=1/p-32, in increasing powers. Nonnegative t covers
# exactly 0 < p <= 1/32. The constant coefficient of a strict gap must be positive.
def mul(*factors):
    out = [1]
    for factor in factors:
        terms = [0] * (len(out) + len(factor) - 1)
        for i, a in enumerate(out):
            for j, b in enumerate(factor):
                terms[i + j] += a * b
        out = terms
    return out


def power(base, exponent):
    return mul(*([base] * exponent))


def check(n):
    w = [30, 1]
    d = [32, 1]
    alpha_numerator = [902, 60, 1]
    triple_numerator = power(w, 3)
    triple_numerator[0] += 2
    targets = {
        "pairs": ([1], [1]),
        "pin": (alpha_numerator, mul(w, d)),
        "triple": (power(alpha_numerator, 2), mul(d, triple_numerator)),
        "below": (alpha_numerator, mul(w, d)),
    }
    ternary = [(v, v.count(0)) for v in product((-1, 0, 1), repeat=n)]
    zeros = [power(w, j) for j in range(n + 1)]
    total, reps = Counter(), Counter()
    for rows, hits, size in directions(n):
        k = len(rows)
        answer = classify(rows, list(map(sum, rows)))
        if answer.rank != k:
            raise ArithmeticError("incorrect rank", rows)
        # The direct return polynomial has one w for each zero in the word.
        lazy = [0] * (n + 1)
        for word, count in ternary:
            if all(dot(row, word) == 0 for row in rows):
                for i, value in enumerate(zeros[count]):
                    lazy[i] += value
        a, b = targets[answer.kind]
        left = mul(a, [2 ** (n - k)], power(d, 2 * k), lazy)
        right = mul(b, [hits], power(alpha_numerator, k), power(d, n))
        if len(left) != len(right):
            raise ArithmeticError("degree mismatch")
        diff = [x - y for x, y in zip(left, right)]
        if answer.kind == "below":
            if min(diff) < 0 or diff[0] == 0:
                raise ArithmeticError("inconclusive coefficient check", rows, diff)
        elif any(diff):
            raise ArithmeticError("claimed equality failed", rows, diff)
        total[answer.kind] += size
        reps[answer.kind] += 1
    return total, reps


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--through", type=int, default=5, choices=range(1, 8))
    stop = parser.parse_args().through
    print("n  representatives  directions  pairs  triple  pin  below")
    for n in range(1, stop + 1):
        counts, reps = check(n)
        print(n, sum(reps.values()), sum(counts.values()),
              *(counts[key] for key in ("pairs", "triple", "pin", "below")), flush=True)
