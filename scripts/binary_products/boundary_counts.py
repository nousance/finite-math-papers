"""Support, capacity and labelled counts at maximal pairs in counts.typ.

The argument d is the real rank of a basic zero-one matrix. The corresponding
sign rank is d+1. Pair arguments a,q include the two zero types.
"""

from __future__ import annotations

import argparse
from collections import defaultdict
from fractions import Fraction
from itertools import combinations, groupby
from math import comb, factorial, prod

from binary_pairs import Span, maximal_pairs
from frontier import _family


def support_size(d):
    """Number of positive entries of C_d, without forming C_d."""
    last = d
    total = 0
    for a, q in sorted(maximal_pairs(d)):
        total += (a - last) * (q - d)
        last = a
    return total


def profile(d):
    """The leading coefficient of d^2 * 2^d, as a rational number."""
    if d < 2:
        raise ValueError("profile uses d >= 2")
    t = Fraction(1 << ((2 * d // 3).bit_length() - 1), d)
    factor = 7 * t - 2 if 2 * t <= 1 else 4 - 5 * t
    return Fraction(3, 8) + (1 - 2 * t) ** 2 * factor / (24 * t)


def split_area(d):
    """Exact area of the simplified rectangle union in the asymptotic proof."""
    points = []
    for k in range(1, d + 1):
        x, y = 1 << k, k << (d - k)
        points.extend(((x, y), (y, x)))
    high = total = 0
    for x, y in sorted(points, reverse=True):
        if y > high:
            total += x * (y - high)
            high = y
    return total


def words(d):
    """All maximal pairs with their distinct normalized threshold words."""
    if d < 1:
        raise ValueError("use positive rank")
    current = {(2, 2): ["I"]}
    for j in range(2, d + 1):
        new = defaultdict(list)
        for a, b in maximal_pairs(j):
            for symbol, parent in (("U", (a // 2, b - 1)), ("I", (a - 1, b // 2))):
                if (a if symbol == "U" else b) % 2:
                    continue
                for w in current.get(parent, ()):
                    new[a, b].append(2 * symbol if j == 2 else w + symbol)
        current = new
    return current


def stabilizer(word):
    """Order of the group of row and column permutations preserving signs up to switches."""
    blocks = [len(list(g)) for _, g in groupby(word)]
    blocks[0] += 1
    return (1 << len(word)) * prod(factorial(n) for n in blocks)


def loss(word):
    """Least deletions losing rank, and number of bad deletions at that size."""
    d = len(word)
    initial = word.rstrip("I")
    if not initial:
        return 1 << (d - 1), d * (d + 1)
    base = initial.rstrip("U")
    return 1 << (d - len(initial)), len(initial) - len(base) + int(not base)


def by_spans(word, b):
    """Direct comparison for small examples and arbitrary deletion depths."""
    d = len(word)
    vectors = [(1,) + tuple((x >> i) & 1 for i in range(d))
               for x in [0, *_family(d, word[1:], "I")]]
    return sum(Span(rows).dim() == d + 1 for rows in combinations(vectors, b))


def choices(word, q, b, enumerate_spans=False):
    if not len(word) + 1 <= b <= q:
        return 0
    least, exceptions = loss(word)
    removed = q - b
    if removed <= least:
        return comb(q, removed) - (exceptions if removed == least else 0)
    if not enumerate_spans:
        raise ValueError("beyond the closed formula; use --spans on small inputs")
    return by_spans(word, b)


def weight(options, q, b, enumerate_spans=False):
    """J_d(a,b,q) divided by a! b!. Supply the words at (a,q)."""
    return sum((Fraction(choices(w, q, b, enumerate_spans), stabilizer(w)) for w in options),
               Fraction(0))


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("d", type=int)
    parser.add_argument("--pair", nargs=2, type=int, metavar=("A", "Q"))
    parser.add_argument("--columns", type=int, help="observed b, defaults to q")
    parser.add_argument("--spans", action="store_true", help="permit direct b-subset enumeration")
    args = parser.parse_args()
    if args.d < 1:
        parser.error("use positive rank")
    if args.pair is None:
        if args.columns is not None:
            parser.error("--columns needs --pair")
        print(f"d={args.d} sign_rank={args.d+1} support={support_size(args.d)}")
        if args.d > 1:
            print(f"leading coefficient at this phase: {profile(args.d)}")
        return
    a, q = args.pair
    options = words(args.d).get((a, q))
    if not options:
        parser.error("need a maximal pair, including both zero types")
    b = q if args.columns is None else args.columns
    if not args.d + 1 <= b <= q:
        parser.error("need d+1 <= b <= q")
    try:
        value = weight(options, q, b, args.spans)
    except ValueError as exc:
        parser.error(str(exc))
    print(f"d={args.d} a={a} b={b} q={q} words={','.join(sorted(options))}")
    print(f"J / ({a}! {b}!) = {value}")
    if a + b <= 1000:
        total = value * factorial(a) * factorial(b)
        if total.denominator != 1:
            raise ArithmeticError("nonintegral coefficient")
        print(f"J = {total}")


if __name__ == "__main__":
    main()
