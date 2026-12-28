"""Count the labelled patterns of Theorem 21.1 and draw from their conditional mixture.

Rational real letters and weights, including zero weights. No floating point is
used in the counts or the draws. Only the reported logarithm is approximate.
"""

from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations_with_replacement
import json
from math import factorial, lcm, log, prod
from random import Random


def rational(value):
    if not isinstance(value, (int, Fraction, str)) or isinstance(value, bool):
        raise ValueError("give letters and weights as integers or rational strings")
    return Fraction(value)


def pick(rng, items):
    """Items are (value, integer mass) pairs with positive total."""
    choice = rng.randrange(sum(weight for _, weight in items))
    for value, weight in items:
        if choice < weight:
            return value
        choice -= weight
    raise ArithmeticError("invalid distribution")


def partitions(k, start=1):
    """Nondecreasing tuples of positive integers with sum k."""
    if k == 0:
        yield ()
    for j in range(start, k + 1):
        for tail in partitions(k - j, j):
            yield (j, *tail)


@dataclass(frozen=True)
class Pattern:
    zeros: int
    sizes: tuple[int, ...]

    @property
    def used(self):
        return self.zeros + sum(self.sizes)

    def placements(self, m):
        numerator = prod(range(m - self.used + 1, m + 1))
        denominator = (
            factorial(self.zeros) * prod(map(factorial, self.sizes))
            * prod(map(factorial, Counter(self.sizes).values()))
        )
        return numerator // denominator


@dataclass(frozen=True)
class Choice:
    ratios: tuple[Fraction, ...]
    anchors: tuple[tuple[Fraction, int], ...]


class Patterns:
    """Expected pattern counts, including both orientations when m = n."""

    def __init__(self, m: int, n: int, k: int, law: dict):
        if any(type(v) is not int for v in (m, n, k)) or not 1 <= k < m <= n:
            raise ValueError("require 1 <= k < m <= n")
        p = {rational(x): rational(y) for x, y in law.items()}
        if len(p) != len(law):
            raise ValueError("two labels denote the same rational number")
        if min(p.values(), default=-1) < 0 or sum(p.values()) != 1 or max(p.values()) == 1:
            raise ValueError("expected a nonconstant probability law")
        self.m, self.n, self.k = m, n, k
        self.scale = lcm(*(v.denominator for v in p.values()))
        self.counts = {x: int(v * self.scale) for x, v in p.items()}
        self.letters = tuple(sorted((x, c) for x, c in self.counts.items() if c))
        self.choices = {j: tuple(self._choices(j)) for j in range(1, k + 1)}
        weights = {j: sum(w for _, w in options) for j, options in self.choices.items()}
        width = min(m, 2 * k)
        self.denominator = self.scale ** (width * n)
        self.masses = {}
        for z in range(k + 1):
            for parts in partitions(k - z):
                shape = Pattern(z, tuple(j + 1 for j in parts))
                if shape.used > m:
                    continue
                weight = (
                    shape.placements(m) * self.counts.get(0, 0) ** (z * n)
                    * prod(weights[j] for j in parts)
                    * self.scale ** ((width - shape.used) * n)
                )
                if weight:
                    self.masses[shape] = weight * (2 if m == n else 1)
        self.total = sum(self.masses.values())

    def _choices(self, j):
        symbols = [x for x, _ in self.letters if x]
        # Generate just the ratio multisets that permit some nonzero anchor.
        seen = set()
        labelled = 0
        for x in symbols:
            for ratios in combinations_with_replacement(sorted(y / x for y in symbols), j):
                if ratios in seen:
                    continue
                seen.add(ratios)
                anchors = tuple(
                    (a, weight * prod(self.counts.get(a * g, 0) for g in ratios))
                    for a, weight in self.letters
                )
                ways = factorial(j) // prod(map(factorial, Counter(ratios).values()))
                labelled += ways
                yield Choice(ratios, anchors), ways * sum(w for _, w in anchors)**self.n
        if self.counts.get(0, 0):
            # Every remaining label forces the whole block to zero. This also
            # covers ratios contributed only by letters of weight zero.
            all_ratios = {y / x for x in self.counts for y in self.counts if x and y}
            extra = len(all_ratios)**j - labelled
            if extra:
                one = (Fraction(1),) * j
                yield Choice(one, ((Fraction(0), 1),)), extra * self.counts[0]**((j + 1) * self.n)

    def expected(self):
        return Fraction(self.total, self.denominator)

    def shares(self):
        return {shape: Fraction(w, self.total) for shape, w in self.masses.items()}

    def sample(self, rng: Random):
        """Draw the table only. This samples the mixture, not an exact-rank oracle."""
        shape = pick(rng, tuple(self.masses.items()))
        places = rng.sample(range(self.m), shape.used)
        rows = [None] * self.m
        for index in places[:shape.zeros]:
            rows[index] = [Fraction(0)] * self.n
        start = shape.zeros
        for size in shape.sizes:
            indices = sorted(places[start:start + size])
            start += size
            block = pick(rng, self.choices[size - 1])
            multipliers = list(block.ratios)
            rng.shuffle(multipliers)
            anchor = [pick(rng, block.anchors) for _ in range(self.n)]
            rows[indices[0]] = anchor
            for i, g in zip(indices[1:], multipliers):
                rows[i] = [g * x for x in anchor]
        for i in range(self.m):
            if rows[i] is None:
                rows[i] = [pick(rng, self.letters) for _ in range(self.n)]
        if self.m == self.n and rng.randrange(2):
            rows = zip(*rows)
        return tuple(map(tuple, rows))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("m", "n", "k"):
        parser.add_argument(name, type=int)
    parser.add_argument("law", help='JSON object such as {"0":"1/4","1":"3/4"}')
    parser.add_argument("--sample", type=int, metavar="SEED", help="also print one seeded draw")
    args = parser.parse_args()
    try:
        law = json.loads(args.law)
        if not isinstance(law, dict):
            raise ValueError("the law must be an object")
        model = Patterns(args.m, args.n, args.k, law)
    except (ValueError, ZeroDivisionError) as error:
        parser.error(str(error))
    print(f"log expected labels {log(model.total) - log(model.denominator):.12g}")
    for shape, share in model.shares().items():
        print(f"zeros {shape.zeros} blocks {shape.sizes} share {float(share):.10g}")
    if args.sample is not None:
        print(json.dumps([[str(x) for x in row] for row in model.sample(Random(args.sample))]))
