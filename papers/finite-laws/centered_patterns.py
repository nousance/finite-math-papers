"""Count centered patterns and draw from their exact incidence mixture.

Use Python 3.10+ with the standard library.
    python3 centered_patterns.py 5 6 2 '{"0":"1/4","1":"3/4"}' --sample 42

An incidence pairs a table with a labelled pattern that holds on it.
The marginal table law weights by multiplicity. It may give higher rank loss
than requested. The displayed logarithm is approximate.

For small rational alphabets. With f positive letters and m-k >= 2, we visit
binom(n+f*f-1,f*f-1) joint histograms across all center types. Even f=3,
n=30 gives 48,903,492 visits. Coefficients require O(|A|^6) pairs of triples
including letters of weight zero. Counts and draws use arbitrary precision.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations, product
import json
from math import comb, factorial, lcm, log, prod
from random import Random


ZERO, ONE = Fraction(0), Fraction(1)


def rational(value):
    if not isinstance(value, (int, Fraction, str)) or isinstance(value, bool):
        raise ValueError("give letters and weights as integers or rational strings")
    return Fraction(value)


def pick(rng, items):
    """Draw from (value, integer weight) pairs of positive total."""
    choices = [(value, w) for value, w in items if w]
    ticket = rng.randrange(sum(w for _, w in choices))
    for value, w in choices:
        if ticket < w:
            return value
        ticket -= w
    raise ArithmeticError("invalid distribution")


def coefficients(alphabet):
    ratios = {t / x for x in alphabet for t in alphabet if x and t}
    mixed = set()
    for (x, y), (u, v) in combinations(product(alphabet, repeat=2), 2):
        det = x * v - y * u
        if det:
            for t, s in product(alphabet, repeat=2):
                a, b = (t * v - s * y) / det, (s * x - t * u) / det
                if a and b:
                    mixed.add((a, b))
    return tuple(sorted(ratios)), tuple(sorted(mixed))


def histograms(n, f):
    for cuts in combinations(range(n + f - 1), f - 1):
        ends = (-1, *cuts, n + f - 1)
        yield tuple(j - i - 1 for i, j in zip(ends, ends[1:]))


def power_product(weights, hist):
    return prod(w ** count for w, count in zip(weights, hist) if count)


def split(rng, labels, size, *, first=False):
    """Uniform subset and complement, optionally requiring the least label."""
    selected = set(rng.sample(labels[1:] if first else labels, size - int(first)))
    if first:
        selected.add(labels[0])
    return sorted(selected), [i for i in labels if i not in selected]


@dataclass(frozen=True)
class Witness:
    """Read rows after transposing if transposed. Indices start at zero.

    forms[i] is None for a zero row or (j, a, b) for a*center + b*row[j].
    The term a*center is absent if center is None. Each free row j has
    (j, 0, 1), and the center class itself uses j = center.
    """

    transposed: bool
    center: int | None
    forms: tuple[tuple[int, Fraction, Fraction] | None, ...]


def partitions(m, rank, pure, mixed=None):
    """Totals by (labels, free rows, minimum number of mixed arms).

    The next block contains the least unused label. At most m-rank excess
    labels can be spent, and at most two mixed arms need to be requested.
    """
    totals = {(0, 0, 0): 1}
    for d in range(1, rank + 1):
        for length in range(d, d + m - rank + 1):
            for need in range(3 if mixed else 1):
                totals[length, d, need] = sum(
                    weight for _, weight in next_block(totals, length, d, need, pure, mixed)
                )
    return totals


def next_block(totals, length, d, need, pure, mixed):
    for s in range(1, length - d + 2):
        ways = comb(length - 1, s - 1)
        yield (s, False), ways * pure[s] * totals.get((length - s, d - 1, need), 0)
        if mixed and s >= 2:
            rest = totals.get((length - s, d - 1, max(0, need - 1)), 0)
            yield (s, True), ways * mixed[s] * rest


class CenteredPatterns:
    """Expected counts, with both orientations for squares in expected()."""

    def __init__(self, m: int, n: int, k: int, law: dict):
        if any(type(v) is not int for v in (m, n, k)) or not 1 <= k < m <= n:
            raise ValueError("require 1 <= k < m <= n")
        if not isinstance(law, dict):
            raise ValueError("the law must be an object")
        p = {rational(x): rational(y) for x, y in law.items()}
        if len(p) != len(law):
            raise ValueError("two labels denote the same rational number")
        if min(p.values(), default=-1) < 0 or sum(p.values()) != 1 or max(p.values()) == 1:
            raise ValueError("expected a nonconstant probability law")
        self.m, self.n, self.k, self.rank = m, n, k, m - k
        self.scale = lcm(*(v.denominator for v in p.values()))
        self.denominator = self.scale ** (m * n)
        counts = {x: int(v * self.scale) for x, v in p.items()}
        self.ratios, self.mixed = coefficients(counts)
        self.letters = tuple(sorted(x for x in counts if counts[x]))
        self.weights = tuple(counts[x] for x in self.letters)
        self.f = len(self.letters)
        self._loops = [
            comb(m, z) * counts.get(0, 0) ** (n * z) for z in range(k + 1)
        ]
        self._copies = [
            tuple(counts.get(b * y, 0) for y in self.letters) for b in self.ratios
        ]
        self._pairs = [
            tuple(counts.get(a * x + b * y, 0) for x in self.letters for y in self.letters)
            for a, b in self.mixed
        ]

        # Each coefficient applies to a whole string, so the sum over
        # coefficients goes outside the product over letters.
        self._fact = [factorial(i) for i in range(n + 1)]
        self._anchor = {}
        self._copy_sum = {}
        self._pure = [0] * (k + 2)
        for h in histograms(n, self.f):
            self._anchor[h] = self._ways(h) * power_product(self.weights, h)
            self._copy_sum[h] = sum(power_product(v, h) for v in self._copies)
            for s in range(1, k + 2):
                self._pure[s] += self._central(h, s)
        self._ordinary = partitions(m, self.rank, self._pure)
        self._cases = [(None, sum(w for _, w in self._ordinary_options()))]
        if self.rank >= 2:
            for h in self._anchor:
                mixed, totals = self._arms(h)
                for case in (1, 2):
                    mass = sum(w for _, w in self._options(case, h, mixed, totals))
                    if mass:
                        self._cases.append(((case, h), mass))
        self.total = (2 if m == n else 1) * sum(w for _, w in self._cases)

    def _ways(self, h):
        return self._fact[sum(h)] // prod(self._fact[t] for t in h)

    def _central(self, h, size):
        return self._anchor[h] * self._copy_sum[h] ** (size - 1)

    def _joint(self, h):
        """For fixed x of type h enumerate y by its counts within each x letter."""
        for joint in product(*(histograms(t, self.f) for t in h)):
            g = tuple(map(sum, zip(*joint)))
            anchor = power_product(self.weights, g) * prod(self._ways(row) for row in joint)
            flat = tuple(t for row in joint for t in row)
            mixed = sum(power_product(v, flat) for v in self._pairs)
            if mixed:
                yield joint, anchor, self._copy_sum[g], mixed

    def _arms(self, h):
        mixed = [0] * (self.k + 2)
        for _, anchor, pure_sum, mixed_sum in self._joint(h):
            for s in range(2, self.k + 2):
                # Exclude exactly those arms whose nonanchors are all pure.
                mixed[s] += anchor * ((pure_sum + mixed_sum) ** (s - 1) - pure_sum ** (s - 1))
        totals = partitions(self.m - 1, self.rank - 1, self._pure, mixed)
        return mixed, totals

    def _ordinary_options(self):
        for z, loops in enumerate(self._loops):
            yield z, loops * self._ordinary[self.m - z, self.rank, 0]

    def _options(self, case, h, mixed, totals):
        """Sizes of loops, center class and (only for case one) special arm."""
        for z, loops in enumerate(self._loops):
            if not loops:
                continue
            length = self.m - z
            for c in range(1, self.k - z + 1):
                base = loops * self._central(h, c)
                if case == 1:
                    # The least label of the exceptional line is central.
                    for s in range(2, self.k - z - c + 3):
                        ways = comb(length, c + s) * comb(c + s - 1, c - 1)
                        rest = self._ordinary.get((length - c - s, self.rank - 2, 0), 0)
                        yield (z, c, s), base * ways * mixed[s] * rest
                else:
                    rest = totals[length - c, self.rank - 1, 2]
                    yield (z, c, 0), base * comb(length, c) * rest

    def expected(self):
        return Fraction(self.total, self.denominator)

    def by_mixed(self):
        """Per-side expectations for zero, one and at least two mixed arms."""
        result = [0, 0, 0]
        for key, w in self._cases:
            result[key[0] if key else 0] += w
        return tuple(Fraction(w, self.denominator) for w in result)

    def _string(self, rng, hist):
        row = [x for x, count in zip(self.letters, hist) for _ in range(count)]
        rng.shuffle(row)
        return row

    def _mixed_options(self, h, d):
        for joint, anchor, pure, mixed in self._joint(h):
            yield (joint, pure, mixed), anchor * ((pure + mixed) ** d - pure ** d)

    def _fill(self, rng, rows, forms, labels, h=None, center=None):
        """Fill a center or pure block, or a mixed arm if center is supplied."""
        j, *rest = labels
        selected = set()
        if center is None:
            g = h or pick(rng, ((g, self._central(g, len(labels))) for g in self._anchor))
            rows[j] = self._string(rng, g)
        else:
            d = len(rest)
            joint, pure, mixed = pick(rng, self._mixed_options(h, d))
            g = tuple(map(sum, zip(*joint)))
            strata = {x: self._string(rng, counts) for x, counts in zip(self.letters, joint)}
            rows[j] = [strata[x].pop() for x in rows[center]]
            number = pick(rng, (
                (t, comb(d, t) * mixed ** t * pure ** (d - t)) for t in range(1, d + 1)
            ))
            selected = set(rng.sample(rest, number))
            flat = tuple(t for row in joint for t in row)
            pairs = [(ab, power_product(v, flat)) for ab, v in zip(self.mixed, self._pairs)]
        forms[j] = (j, ZERO, ONE)
        copies = [(b, power_product(v, g)) for b, v in zip(self.ratios, self._copies)]
        for i in rest:
            if i in selected:
                a, b = pick(rng, pairs)
                rows[i] = [a * x + b * y for x, y in zip(rows[center], rows[j])]
            else:
                a, b = ZERO, pick(rng, copies)
                rows[i] = [b * y for y in rows[j]]
            forms[i] = (j, a, b)

    def draw(self, rng: Random):
        """Return (table, witness) sampled jointly, with exact integer weights."""
        rows, forms = [None] * self.m, [None] * self.m
        key = pick(rng, self._cases)
        center, mixed, totals = None, None, self._ordinary
        need, d = 0, self.rank
        if key:
            case, h = key
            weights, partitions_h = self._arms(h)
            z, c, s = pick(rng, self._options(case, h, weights, partitions_h))
        else:
            z = pick(rng, self._ordinary_options())
        loops, labels = split(rng, list(range(self.m)), z)
        for i in loops:
            rows[i] = [ZERO] * self.n
        if key:
            component, labels = split(rng, labels, c + s)
            central, arm = split(rng, component, c, first=True)
            center = central[0]
            self._fill(rng, rows, forms, central, h)
            d -= 1
            if arm:
                self._fill(rng, rows, forms, arm, h, center)
                d -= 1
            else:
                need, mixed, totals = 2, weights, partitions_h
        while d:
            options = next_block(totals, len(labels), d, need, self._pure, mixed)
            size, is_mixed = pick(rng, options)
            block, labels = split(rng, labels, size, first=True)
            if is_mixed:
                self._fill(rng, rows, forms, block, h, center)
                need = max(0, need - 1)
            else:
                self._fill(rng, rows, forms, block)
            d -= 1
        transposed = self.m == self.n and bool(rng.randrange(2))
        table = tuple(map(tuple, zip(*rows) if transposed else rows))
        return table, Witness(transposed, center, tuple(forms))

    def sample(self, rng: Random):
        return self.draw(rng)[0]


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("m", "n", "k"):
        parser.add_argument(name, type=int)
    parser.add_argument("law", help='JSON object such as {"0":"1/4","1":"3/4"}')
    parser.add_argument("--sample", type=int, metavar="SEED", help="also print one seeded draw")
    args = parser.parse_args()
    try:
        model = CenteredPatterns(args.m, args.n, args.k, json.loads(args.law))
    except (ValueError, ZeroDivisionError) as error:
        parser.error(str(error))
    print(f"log expected labels {log(model.total) - log(model.denominator):.12g}")
    for name, value in zip(("0", "1", ">=2"), model.by_mixed()):
        print(f"per side mixed {name} expected {value}")
    if args.sample is not None:
        print(json.dumps([[str(x) for x in row] for row in model.sample(Random(args.sample))]))
