"""Integer versions of the preassigned designs in Theorem 5.6.

Orders of risk do not prescribe numerical constants. Each returned plan
describes the particular construction in the proof, not a finite optimum.
"""

from __future__ import annotations

from argparse import ArgumentParser
from dataclasses import dataclass
from math import isqrt


@dataclass(frozen=True)
class Batch:
    purpose: str
    length: int
    groups: int

    @property
    def trials(self):
        return self.length * self.groups


def check(budget, block, types):
    if not all(isinstance(i, int) and i >= 1 for i in (budget, block, types)):
        raise ValueError("budget, block size and number of types must be positive integers")
    threshold = block * (2 * types - 1)
    if budget < threshold:
        raise ValueError(f"every group would be shorter than the identification threshold {threshold}")
    return threshold


def equal_groups(budget, block, types):
    """Largest integer at or below the balancing scale, respecting the threshold."""
    threshold = check(budget, block, types)
    if types == 1:
        return [Batch("empirical", budget, 1)]
    # n ** (2L - 1) <= T ** (L - 1). Cancel the common scale before
    # taking powers in cases where even sqrt(T) is below L.
    if threshold >= isqrt(budget):
        return [Batch("equal", threshold, budget // threshold)]
    left, right = threshold, isqrt(budget) + 1
    power = budget ** (threshold - 1)
    while left + 1 < right:
        mid = (left + right) // 2
        if mid ** (2 * threshold - 1) <= power:
            left = mid
        else:
            right = mid
    return [Batch("equal", left, budget // left)]


def _labelled_pair(level):
    base = 4 ** level
    yield Batch("anchor", base, 1)
    yield Batch("mean", 1, base)
    for i in range(level + 1):
        count = 1 + isqrt(8 ** i - 1)
        yield Batch("distance", 4 ** (level - i), count)


def _several(level, threshold):
    for j in range(level + 1):
        for purpose in ("pilot", "fit"):
            yield Batch(purpose, threshold * 4 ** j, 4 ** (level - j))


def mixed_groups(budget, block, types):
    """Use the largest complete level allowed by the prescribed budget."""
    threshold = check(budget, block, types)
    if types == 1:
        return [Batch("empirical", budget, 1)]
    chosen = [Batch("single", budget, 1)]
    level = 0
    while True:
        if (block, types) == (1, 2):
            plan = list(_labelled_pair(level))
        else:
            plan = list(_several(level, threshold))
        if sum(row.trials for row in plan) > budget:
            return chosen
        chosen = plan
        level += 1


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--budget", type=int, default=4608, help="total number of trials")
    parser.add_argument("--block", type=int, default=3, help="size of the largest fixed block")
    parser.add_argument("--types", type=int, default=2, help="upper bound on the number of types")
    args = parser.parse_args()
    try:
        for label, build in [("equal", equal_groups), ("several", mixed_groups)]:
            plan = build(args.budget, args.block, args.types)
            print(label, "groups", sum(row.groups for row in plan),
                  "trials", sum(row.trials for row in plan), "of", args.budget)
            for row in plan:
                print(f"  {row.purpose:10} {row.groups} groups of {row.length}")
    except ValueError as error:
        parser.error(str(error))
