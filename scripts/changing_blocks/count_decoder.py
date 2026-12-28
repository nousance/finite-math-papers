"""Linear recovery of labelled count probabilities from changing blocks.

The table for each block is conditional on that block. Outside counts are in
slot order. Inside counts are a sorted tuple, or a one-element tuple for a
pooled total. Input may be sparse. Use Fraction for exact probability inputs.
"""

from __future__ import annotations

from collections import defaultdict
from fractions import Fraction
from itertools import combinations
from math import comb, factorial, prod


def counts(m, n):
    """Weak compositions of n in m named slots."""
    if m == 1:
        yield (n,)
        return
    for first in range(n + 1):
        for tail in counts(m - 1, n - first):
            yield (first,) + tail


def _parts(m, b):
    if not (isinstance(m, int) and isinstance(b, int) and 2 <= b < m):
        raise ValueError("the block size must satisfy 2 <= b < m")
    return [(m + j) // (b - 1) for j in range(b - 1)]


def cutoff(m, b):
    """First group size where universal linear recovery fails."""
    return sum(comb(k, 2) for k in _parts(m, b))


def comparison_bound(m, b, h, n, *, arbitrary=False, at_threshold=None):
    """Theorem 5.4. Supply a proved bound at size r to replace the prefactor."""
    limit = prod(factorial(k) for k in _parts(m, b))
    if not isinstance(h, int) or h < 1 or 2 * h >= limit:
        raise ValueError("need h >= 1 and 2h < F(m,b)")
    r = 2 * h if arbitrary else 2 * h - 1
    if not isinstance(n, int) or n < r:
        raise ValueError(f"need at least {r} trials")
    c = m ** r * (8 * r + 1) ** (7 * r * r) if at_threshold is None else Fraction(at_threshold)
    if c < 1:
        raise ValueError("the comparison cannot have constant below one")
    if n == r:
        return c
    last = (2 * m) ** h if arbitrary else 2 ** r
    return c * (sum(2 ** j * comb(n, j) for j in range(r)) + last * comb(n, r))


def missed_pair_probability(m, b, groups):
    """Probability that at least two slots always remain inside the block.

    Groups draw independent uniform b-subsets. This is a design probability,
    not the risk of a particular estimator.
    """
    _parts(m, b)
    if not isinstance(groups, int) or groups <= 0:
        raise ValueError("need a positive integer number of groups")
    return sum(
        (-1) ** j * (j - 1) * comb(m, j) * Fraction(comb(b, j), comb(m, j)) ** groups
        for j in range(2, b + 1)
    )


def _report(a, block, pooled):
    outside = tuple(c for i, c in enumerate(a) if i not in block)
    inside = [a[i] for i in block]
    return outside, (sum(inside),) if pooled else tuple(sorted(inside))


class Decoder:
    """Build the rational left inverse in Proposition 5.2 for small parameters.

    The number of labelled count vectors is binom(m+n-1, n). The inverse
    can be dense. Build once and reuse for multiple sets of measurements.
    """

    def __init__(self, m, b, n, *, pooled=False):
        if not isinstance(n, int) or n < 0 or n >= cutoff(m, b):
            raise ValueError("linear recovery requires 0 <= n < d(m,b)")
        self.blocks = tuple(combinations(range(m), b))
        self.pooled = pooled
        self.vectors = sorted(counts(m, n), key=lambda a: -sum(x * x for x in a))
        self._fibres = {block: defaultdict(list) for block in self.blocks}
        for block in self.blocks:
            for a in self.vectors:
                self._fibres[block][_report(a, block, pooled)].append(a)
        self._inverse = {}
        for a in self.vectors:
            tied = [block for block in self.blocks if len({a[i] for i in block}) == 1]
            if pooled:
                zeros = [block for block in tied if a[block[0]] == 0]
                tied = zeros or tied
            weight = Fraction(1, len(tied))
            row = defaultdict(Fraction)
            for block in tied:
                event = _report(a, block, pooled)
                row[block, event] += weight
                for other in self._fibres[block][event]:
                    if other != a:
                        for column, value in self._inverse[other].items():
                            row[column] -= weight * value
            self._inverse[a] = {key: value for key, value in row.items() if value}

    def report(self, labelled):
        """Apply the forward map to a signed table on labelled count vectors."""
        if set(labelled).difference(self._inverse):
            raise ValueError("invalid count vector")
        return {
            block: {
                event: sum(Fraction(labelled.get(a, 0)) for a in fibre)
                for event, fibre in table.items()
            }
            for block, table in self._fibres.items()
        }

    def decode(self, tables):
        """Apply the inverse. A missing event means zero, a missing block is an error."""
        if set(tables) != set(self.blocks):
            raise ValueError("supply exactly one conditional table for each named block")
        for block, table in tables.items():
            if set(table).difference(self._fibres[block]):
                raise ValueError(f"invalid event for block {block}")
        return {
            a: sum(weight * Fraction(tables[block].get(event, 0))
                   for (block, event), weight in row.items())
            for a, row in self._inverse.items()
        }

    def error_bound(self):
        """Sum over blocks of the largest absolute column sum in that block."""
        costs = {block: defaultdict(Fraction) for block in self.blocks}
        for row in self._inverse.values():
            for (block, event), value in row.items():
                costs[block][event] += abs(value)
        return sum(max(table.values(), default=0) for table in costs.values())


def nearest_probability(values):
    """One nearest probability vector in l1. Input must have at least one cell."""
    if not values:
        raise ValueError("empty table")
    positive = {a: max(Fraction(v), Fraction()) for a, v in values.items()}
    mass = sum(positive.values())
    if mass == 0:
        return {a: Fraction(1, len(values)) for a in values}
    return {a: v / mass for a, v in positive.items()}


if __name__ == "__main__":
    print("m b n   d   cells   inverse bounds (lost labels, pooled)")
    for m, b, n in [(3, 2, 2), (4, 2, 3), (4, 2, 5), (5, 3, 3), (6, 3, 4)]:
        lost = Decoder(m, b, n)
        pooled = Decoder(m, b, n, pooled=True)
        print(m, b, n, " ", cutoff(m, b), " ", len(lost.vectors),
              " ", lost.error_bound(), pooled.error_bound())
    demo = Decoder(4, 2, 3, pooled=True)
    labelled = {(1, 1, 1, 0): Fraction(2, 3), (2, 0, 1, 0): Fraction(1, 3)}
    reports = demo.report(labelled)
    print("First pair pooled, total 2 with outside (1,0):", reports[0, 1][(1, 0), (2,)])
    print("Recovered probability of (1,1,1,0):", demo.decode(reports)[1, 1, 1, 0])
    print("At n=4 with h=2 against h=2:", comparison_bound(
        4, 2, 2, 4, at_threshold=demo.error_bound(),
    ))
