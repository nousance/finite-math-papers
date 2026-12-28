"""Replay Paper 7's leading-digit reduction after the controls have been chosen.

The vector equation is sum(weights[i] * bit[i]) == target.
Controls occupy the first h indices. Each Test has at most one other bit.
"""

from __future__ import annotations

from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import product
from math import comb

from threshold import Test, branch, checked_rows


@dataclass(frozen=True)
class Count:
    lower: int
    upper: int
    retained_settings: int
    marked_bits: int
    cosets: int
    samples: int


class Labels:
    """An affine space over F2, encoded by packed bit vectors."""

    def __init__(self, labels):
        labels = iter(labels)
        self.origin = next(labels)
        self.basis = {}
        for label in labels:
            difference = self.reduce(label)
            if difference:
                self.basis[difference.bit_length() - 1] = difference

    def reduce(self, label):
        difference = label ^ self.origin
        for position in sorted(self.basis, reverse=True):
            if difference >> position & 1:
                difference ^= self.basis[position]
        return difference


class AffineTotals:
    """Interpolate totals from the first affinely independent control settings."""

    def __init__(self):
        self.basis = {}

    def reduce(self, bits):
        row = [Fraction(1), *map(Fraction, bits)]
        prediction = Counter()
        for pivot, (vector, total) in self.basis.items():
            if scale := row[pivot]:
                row = [a - scale * b for a, b in zip(row, vector)]
                for j, b in enumerate(total):
                    prediction[j] += scale * b
        return row, prediction

    def insert(self, bits, values):
        row, prediction = self.reduce(bits)
        if any(row):
            pivot = next(i for i, value in enumerate(row) if value)
            divisor = row[pivot]
            self.basis[pivot] = (
                tuple(x / divisor for x in row),
                tuple((value - prediction[j]) / divisor for j, value in enumerate(values)),
            )

    def evaluate(self, bits, width):
        row, totals = self.reduce(bits)
        if any(row) or any(v.denominator != 1 for v in totals.values()):
            raise ArithmeticError("point outside the integer observations")
        return tuple(int(totals[j]) for j in range(width))


def label_at(rows, h, bits):
    """On feasible settings the parity of each shift records whether it is nonzero."""
    label = 0
    for j, row in enumerate(rows):
        base = row.offset + sum(c * bits[i] for i, c in row.terms if i < h)
        for i, c in row.terms:
            if i >= h:
                if abs(c) != abs(row.target):
                    raise ValueError("absorb bits with coefficients other than ±target first")
                if not (base in (0, row.target) and base + c in (0, row.target)):
                    label |= 1 << j
    return label


def binomial_sum(free, target):
    """Coefficient of the required monomial, grouping equal vector weights."""
    zero = (0,) * len(target)
    factor = 1 << free.get(zero, 0)
    groups = sorted((n, w) for w, n in free.items() if w != zero)
    if not groups:
        return factor if target == zero else 0
    # Reserve the largest group for one exact divisibility check at each final state.
    last_n, last_w = groups.pop()
    dp = {zero: factor}
    for n, w in groups:
        next_dp = Counter()
        for i in range(n + 1):
            multiplicity = comb(n, i)
            for total, ways in dp.items():
                new = tuple(a + i * b for a, b in zip(total, w))
                next_dp[new] += ways * multiplicity
        dp = next_dp
    j = next(i for i, value in enumerate(last_w) if value)
    answer = 0
    for total, ways in dp.items():
        i = (target[j] - total[j]) // last_w[j]
        if 0 <= i <= last_n and all(
            a + i * b == c for a, b, c in zip(total, last_w, target)
        ):
            answer += ways * comb(last_n, i)
    return answer


def count(weights, target, h: int, tests: list[Test], q: int, upper_scale: int) -> Count:
    """Count retained assignments, with a rigorous upper bound for omitted ones.

    q is the smaller scale. Setting both scales equal to k gives the exact count.
    The code stores actual integer vectors and interpolates in the controls.
    It does not construct the abstract short encoding used to bound the number of sizes.
    """
    weights = tuple(tuple(w) for w in weights)
    target = tuple(target)
    k = len(weights)
    if not 0 <= h <= k or not 0 <= q <= upper_scale <= k:
        raise ValueError("out-of-range controls or scales")
    if any(len(w) != len(target) or any(type(x) is not int for x in w)
           for w in (*weights, target)):
        raise ValueError("expected integer vectors of the same dimension")
    rows = checked_rows(k, tests)
    for row in rows:
        outer = [c for i, c in row.terms if i >= h]
        if len(outer) > 1 or (outer and abs(outer[0]) != abs(row.target)):
            raise ValueError("reduce the tests to at most one ±target exterior term")
    settings = []
    for bits in product((0, 1), repeat=h):
        forced, _ = branch(rows, dict(enumerate(bits)))
        if forced is not None:
            settings.append((bits, label_at(rows, h, bits), forced))
    if not settings:
        return Count(0, 0, 0, 0, 0, 0)
    light = [label for _, label, forced in settings if len(forced) <= q]
    if not light:
        raise ValueError("the smaller affine span is empty, increase q")
    small = Labels(light)
    large = Labels(label for _, label, forced in settings if len(forced) <= upper_scale)
    marked = {i for _, _, forced in settings if len(forced) <= q for i in forced}
    unmarked = set(range(h, k)) - marked
    groups = {}
    retained = []
    for bits, label, forced in settings:
        if large.reduce(label):
            continue
        key = small.reduce(label)
        fixed = unmarked.intersection(forced)
        free = Counter(weights[i] for i in unmarked - fixed)
        if key not in groups:
            groups[key] = free, AffineTotals()
        histogram, affine = groups[key]
        if free != histogram:
            raise ArithmeticError("free histogram changed in one coset")
        totals = tuple(sum(weights[i][j] * forced[i][0] for i in fixed)
                       for j in range(len(target)))
        affine.insert(bits, totals)
        marked_values = {i: forced[i][0] for i in marked if i in forced}
        retained.append((bits, key, marked_values, totals))

    answer = 0
    for bits, key, marked_values, observed in retained:
        histogram, affine = groups[key]
        totals = affine.evaluate(bits, len(target))
        if totals != observed:
            raise ArithmeticError("interpolation changed the forced total")
        free = histogram.copy()
        free.update(weights[i] for i in marked - marked_values.keys())
        ones = [i for i, bit in enumerate(bits) if bit]
        ones.extend(i for i, bit in marked_values.items() if bit)
        needed = tuple(t - totals[j] - sum(weights[i][j] for i in ones)
                       for j, t in enumerate(target))
        answer += binomial_sum(free, needed)
    omitted = len(settings) - len(retained)
    upper = answer + (omitted << max(0, k - h - upper_scale - 1))
    return Count(
        answer, upper, len(retained), len(marked), len(groups),
        sum(len(affine.basis) for _, affine in groups.values()),
    )
