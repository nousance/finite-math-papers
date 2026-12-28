"""Verify a frame without its plan, data bits or requested number of open sets.

A positive point sees the core points incomparable to it. All other core
points are below it. Negative levels reverse this rule. Levels on each
side come farthest first, hence their masks must grow by containment.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from collections import Counter
from functools import lru_cache


def _weighted_count(blocked, shared, private):
    """Count all choices, including the empty one, outside the common core.

    Divide the points into two groups. A core bit excluded by only one
    point in the first group and no other point gives two choices when
    that point is skipped. Branch only on the core bits that can still
    interact. The second group is small enough to enumerate outright.
    """
    front = [i for i, n in enumerate(private) if n > 1]
    tail = [mask for mask, n in zip(blocked, private) if n <= 1]
    middle = 0
    body = 0
    for i in front:
        middle |= blocked[i] & shared
    for mask in tail:
        body |= mask
    body &= ~middle
    # Pack the intervening runs into the low bits. Their original core
    # coordinates no longer matter, only their incidences.
    runs = []
    cursor, remaining = 0, middle
    while remaining:
        low = (remaining & -remaining).bit_length() - 1
        length = ((remaining >> low) ^ ((remaining >> low) + 1)).bit_length() - 1
        run = ((1 << length) - 1) << low
        runs.append((low - cursor, run))
        cursor += length
        remaining ^= run

    def compact(mask):
        return sum((mask & run) >> shift for shift, run in runs)

    active = (1 << cursor) - 1
    fields = [compact(blocked[i]) for i in front]
    costs = [private[i] for i in front]
    suffix = [compact(mask) for mask in tail]
    buckets = Counter()

    def expand(i, allowed, rest):
        if i == len(tail):
            buckets[allowed] += 1 << rest.bit_count()
            return
        expand(i + 1, allowed, rest)
        expand(i + 1, allowed & ~suffix[i], rest & ~tail[i])

    expand(0, active, body)
    # First count the choices with no middle bit, then those using at
    # least one. The latter recursion can stop as soon as no bit remains.
    base = sum(buckets.values())
    for n in costs:
        base *= 1 + (1 << n)
    buckets.pop(0, None)
    weights = list(buckets.items())

    @lru_cache(maxsize=16384)
    def branch(i, available):
        if not available:
            return 0
        if i == len(front):
            return sum(
                cost * ((1 << (mask & available).bit_count()) - 1)
                for mask, cost in weights
            )
        hit = available & fields[i]
        skip = branch(i + 1, available)
        take = skip if not hit else branch(i + 1, available ^ hit)
        return (skip << costs[i]) + take

    total = base + branch(0, active)
    branch.cache_clear()
    return total


def _level_count(masks):
    """Sum the numbers of extensions of nonempty subsets of a single level.

    At a branch, a core point seen by every remaining point can be chosen
    freely. Factor those choices out before remembering the remaining state.
    This recursion works for any level, with no knowledge of address codes.
    """
    if len(masks) == 1:
        return 1 << masks[0].bit_count()
    common = union = masks[0]
    for mask in masks[1:]:
        common &= mask
        union |= mask
    active = union ^ common
    if not active:
        return ((1 << len(masks)) - 1) << common.bit_count()
    blocked = [union ^ mask for mask in masks]
    seen = shared = 0
    for mask in blocked:
        shared |= seen & mask
        seen |= mask
    private = [(mask & ~shared).bit_count() for mask in blocked]
    if len(masks) >= 12 and sum(n <= 1 for n in private) <= 10:
        total = _weighted_count(blocked, shared, private)
        return (total - (1 << active.bit_count())) << common.bit_count()
    shift = (active & -active).bit_length() - 1
    groups = Counter((mask & active) >> shift for mask in masks)
    vertices = list(groups)
    active >>= shift
    # A zero in live[i] means the remaining choices no longer constrain
    # that core point. No core vertices outside the initial union can join
    # a nonempty set of selected level points.
    live = [0] * (len(groups) + 1)
    for i in reversed(range(len(groups))):
        live[i] = live[i + 1] | (active ^ vertices[i])

    @lru_cache(maxsize=32768)
    def count(i, available):
        if not available:
            return 1 << suffix_size[i]
        mask = vertices[i]
        remaining = available & live[i + 1]
        extra = available ^ remaining
        skip = count(i + 1, remaining) << extra.bit_count()
        choose = count(i + 1, remaining & mask) << (extra & mask).bit_count()
        return skip + ((1 << groups[mask]) - 1) * choose

    suffix_size = [0] * (len(groups) + 1)
    for i in reversed(range(len(groups))):
        suffix_size[i] = suffix_size[i + 1] + groups[vertices[i]]
    total = count(0, active) - (1 << active.bit_count())
    count.cache_clear()
    return total << common.bit_count()


def _integer(x):
    return type(x) is int and x >= 0


def levels(frame):
    """Validate the representation and yield (side, masks, repetitions)."""
    if not isinstance(frame, dict) or set(frame) != {"core", "positive", "negative"}:
        raise ValueError("expected a core size and two sides")
    core = frame["core"]
    if not _integer(core):
        raise ValueError("invalid core size")
    for side in ("positive", "negative"):
        if not isinstance(frame[side], list):
            raise ValueError("side must be a list of levels")
        previous = 0
        for item in frame[side]:
            if isinstance(item, dict) and set(item) == {"prefix", "repeat"}:
                i, repeat = item["prefix"], item["repeat"]
                if not _integer(i) or i > core or not _integer(repeat) or repeat == 0:
                    raise ValueError("invalid singleton run")
                masks = [(1 << i) - 1]
            elif isinstance(item, list) and item:
                if not all(isinstance(x, str) and re.fullmatch("[0-9a-fA-F]+", x) for x in item):
                    raise ValueError("core sets must be hexadecimal strings")
                masks = [int(x, 16) for x in item]
                repeat = 1
            else:
                raise ValueError("a level must be a nonempty list or a singleton run")
            combined = 0
            for mask in masks:
                if mask.bit_length() > core:
                    raise ValueError("a point sees a nonexistent core point")
                if previous & ~mask:
                    raise ValueError("nearer points must see everything the farther points see")
                combined |= mask
            previous = combined
            yield side, masks, repeat


def verify(frame):
    """Return (points, open sets) for the represented T0 topology."""
    data = list(levels(frame))
    n = frame["core"] + sum(len(block) * run for _, block, run in data)
    total = 1 << frame["core"]
    for _, masks, repeat in data:
        total += repeat * _level_count(masks)
    return n, total


def neighbourhoods(frame):
    """One bit mask per point, specifying its smallest open set (including itself)."""
    data = list(levels(frame))
    core = frame["core"]
    down = [1 << i for i in range(core)]
    base = (1 << core) - 1
    ranges = []
    for side, masks, repeat in data:
        for _ in range(repeat):
            ranges.append((side, len(down), masks))
            down.extend([0] * len(masks))
    # Visit from the lowest negative level to the highest positive level.
    lower = 0
    for side, start, masks in ranges:
        if side != "negative":
            continue
        for x, mask in enumerate(masks, start):
            down[x] = lower | (1 << x)
            below_core = base ^ mask
            while below_core:
                bit = below_core & -below_core
                down[bit.bit_length() - 1] |= 1 << x
                below_core ^= bit
        lower |= ((1 << len(masks)) - 1) << start
    for side, start, masks in reversed(ranges):
        if side != "positive":
            continue
        for x, mask in enumerate(masks, start):
            down[x] = lower | (base ^ mask) | (1 << x)
        lower |= ((1 << len(masks)) - 1) << start
    return down


def section(rows):
    """Forbid a pair of input bits for every strict comparability."""
    for i, down in enumerate(rows):
        others = down ^ (1 << i)
        while others:
            bit = others & -others
            j = bit.bit_length() - 1
            yield min(i, j), max(i, j)
            others ^= bit


def decimal(number):
    chunks = []
    while number >= 10 ** 900:
        number, last = divmod(number, 10 ** 900)
        chunks.append(f"{last:0900d}")
    return str(number) + "".join(reversed(chunks))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", choices=("count", "hex", "topology", "section"), default="count")
    args = parser.parse_args()
    try:
        frame = json.load(sys.stdin)
        points, total = verify(frame)
    except (ValueError, RecursionError) as exc:
        parser.error(str(exc))
    print(f"{points} points", file=sys.stderr)
    if args.output in ("count", "hex"):
        print(decimal(total) if args.output == "count" else hex(total))
    elif args.output == "topology":
        print(json.dumps([format(x, "x") for x in neighbourhoods(frame)]))
    else:
        print(points)
        for a, b in section(neighbourhoods(frame)):
            print(a, b)
