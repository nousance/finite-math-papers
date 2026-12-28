"""Single-pass construction of an order with a prescribed number of open sets.

Run in this directory, for example
    python3 construct_order.py --points 515 --count 0xffffffffffffffff
    python3 construct_order.py --points 1153 --count 10^300+2026
The stream specifies the order only. Pipe it to verify_order.py to recount.
"""

from __future__ import annotations

import argparse
import json
import re
import sys
from functools import lru_cache
from itertools import product
from math import prod

from order_windows import cap, compressed
from orders import block
from window_ranges import certificate, plan_for


def _require(ok, reason):
    if not ok:
        raise ArithmeticError(reason)


def as_number(text):
    """Decimal, binary or hexadecimal integer, or base^exponent with a decimal offset."""
    match = re.fullmatch(r"(\d+)\^(\d+)([+-]\d+)?", text)
    if match:
        base, exponent, delta = match.groups()
        return int(base) ** int(exponent) + int(delta or 0)
    # int(text, 10) can have a digit limit. Keep the interpreter default.
    if text.isdecimal():
        value = 0
        for i in range(0, len(text), 900):
            chunk = text[i:i + 900]
            value = value * 10 ** len(chunk) + int(chunk)
        return value
    return int(text, 0)


def _bits(level):
    return [format(mask, "x") for mask in level]


def _prefixes(exponents):
    """One list item per distinct prefix, farthest singleton levels first."""
    return [{"prefix": i, "repeat": k} for i, k in sorted(exponents.items()) if k]


def _powers(total, cells, least, largest):
    """Correct the count, splitting powers or compressing windows as needed."""
    _require(0 <= least <= largest, "invalid power range")
    _require(cells << least <= total <= cells << largest, "power sum outside bounds")
    _require(total % (1 << least) == 0, "incorrect residue before correction")
    result = {largest: total >> largest}
    low = total % (1 << largest)
    while low:
        place = low.bit_length() - 1
        result[place] = 1
        low ^= 1 << place
    gap = cells - sum(result.values())
    if gap < 0:
        # The binary expansion would spend too many points. Use windows
        # below the largest place, then add the full-core singletons.
        head = result[largest]
        body = (total % (1 << largest)) >> least
        levels = compressed(largest - least, body, cells - head, least)
        return [_bits(level) for level in levels] + _prefixes({largest: head})
    for place in range(largest, least, -1):
        take = min(gap, result.get(place, 0))
        if take:
            result[place] -= take
            result[place - 1] = result.get(place - 1, 0) + 2 * take
            gap -= take
        if not gap:
            break
    _require(not gap, "not enough splittable powers")
    return _prefixes(result)


def _frame(core, positive, negative):
    return {"core": core, "positive": positive, "negative": negative}


def short_order(n, y):
    """The elementary range, without recursion proportional to the point count."""
    lo, hi = 0, y.bit_length()
    while hi - lo > 1:
        mid = (hi + lo) // 2
        if (1 << mid) - mid <= y - n:
            lo = mid
        else:
            hi = mid
    core = lo
    return _frame(core, _powers(y - (1 << core), n - core, 0, core), [])


def find_plan(n, z):
    plan = plan_for(n, z)
    if plan and certificate(plan, n, z):
        return plan
    raise ValueError(
        f"no certificate for n={n}, floor(log2 count)={z} in this constructor; "
        "membership is undecided by this search",
    )


def _baseline(ell, t, g):
    """Block contribution without data bonuses, minus the actual empty-set term."""
    q = 1 << ell
    weights = [3 * t, 2 * t] + [t << i for i in range(1, ell)] + [2 * t] * (2 * g)
    raw = (2 * t + 1) * prod(1 + (1 << w) for w in weights)
    return (raw - (1 << (sum(weights) + q))) << (2 * t - 1)


def _compatible(ell, g):
    """Yield (layer, masks) for proper subsets of addresses, in layer order.

    Layer j means missing weight t*(j+2*g+2). A set containing both
    members of a check pair or both parity points can be skipped.
    A mask has one bit for each compatible address. Keep its multiplicity.
    """
    q = 1 << ell
    all_rows = (1 << q) - 1
    even = all_rows // 3
    by_pop = [0] * ell
    for r in range(0, q, 2):
        by_pop[ell - 1 - r.bit_count()] |= 3 << r
    # Index masks by extra weight after accounting for the position points.
    checks = [[] for _ in range(2 * g + 4)]
    for digits in product((-1, 0, 1), repeat=g):
        mask = sum(by_pop[k] for k in range(ell)
                   if all(a == -1 or a == k >> i & 1 for i, a in enumerate(digits)))
        if mask:
            shift = 2 * digits.count(-1)
            checks[shift].append(mask & even)
            checks[shift + 1].append(mask & (even << 1))
            checks[shift + 3].append(mask)

    @lru_cache(maxsize=4 * g + 10)
    def positions(missing):
        # Addresses containing all chosen position points are the binary
        # submasks of the missing positions, with either parity.
        bits = 3
        while missing:
            step = missing & -missing
            bits |= bits << step
            missing ^= step
        return bits

    for j in range(q + 2 * g + 2):
        masks = {}
        for shift in range(j & 1, min(j + 1, len(checks)), 2):
            missing = j - shift
            if missing >= q:
                continue
            possible = positions(missing)
            for check in checks[shift]:
                mask = check & possible
                if mask and mask.bit_length() <= j - 1:
                    masks[mask] = masks.get(mask, 0) + 1
        yield j, masks


def _selector_sum(t, data, ones):
    """D(I) of the single-pass proof, memoised only on already-written words."""

    @lru_cache(maxsize=50000)
    def tail(i, mask):
        if not mask:
            return 0
        if not mask & (mask - 1):
            return 1 << (t - i)
        if i == t:
            return (1 << mask.bit_count()) - 1
        other = mask & (mask - 1)
        if not other & (other - 1):
            last = data[other.bit_length() - 1]
            first = data[(mask ^ other).bit_length() - 1]
            agree = t - i - ((last ^ first) >> i).bit_count()
            return (2 << (t - i)) + (1 << agree)
        high = mask & ones[i]
        if high == 0 or high == mask:
            return tail(i + 1, mask) << 1
        return tail(i + 1, mask) + tail(i + 1, high) + tail(i + 1, mask ^ high)

    @lru_cache(maxsize=4096)
    def bonus(mask):
        if not mask & (mask - 1):
            return ((2 << t) - 1 + data[mask.bit_length() - 1]) << (t - 1)
        total = ((1 << mask.bit_count()) - 1) << (2 * t - 1)
        for i, column in enumerate(ones):
            high = mask & column
            total += (tail(i + 1, mask ^ high) + 2 * tail(i + 1, high)) << (2 * i)
        return total

    return bonus, tail


def encode(ell, t, g, residual):
    """Return words and full bonus in units of 2^h. The baseline was subtracted."""
    q = 1 << ell
    data = [0] * q
    ones = [0] * t
    bonus, tail = _selector_sum(t, data, ones)
    current = 0
    initial = t * (2 * g + 3) - 1
    for j, masks in _compatible(ell, g):
        current += sum(k * bonus(mask) for mask, k in masks.items()) << (t * (j + 2 * g + 2))
        r = j - 1
        if 0 <= r < q:
            place = initial + t * r
            word = (((residual - current) >> place) + 1) % (1 << t)
            data[r] = word
            for i in range(t):
                if word >> i & 1:
                    ones[i] |= 1 << r
            current += ((2 << t) - 1 + word) << place
    tail.cache_clear()
    bonus.cache_clear()
    return data, current


def planned(n, y, plan):
    """Use the certificate to write the low part and correct the high part."""
    z = y.bit_length() - 1
    _require(certificate(plan, n, z), "invalid plan for target")
    core = z - 2
    start = plan.a[1]
    total = (1 << core) + (1 << start) - 1
    for k, params in enumerate(plan.blocks, 1):
        total += _baseline(*params) << plan.h[k]
    first = (y - total) % (1 << start)
    total += first
    sides = [[_bits([(1 << (j + (first >> j & 1))) - 1]) for j in range(start)], []]
    for k, (ell, t, g) in enumerate(plan.blocks, 1):
        h = plan.h[k]
        words, correction = encode(ell, t, g, (y - total) >> h)
        total += correction << h
        bits = [(word >> i) & 1 for word in words for i in range(t)]
        sides[k % 2].append(_bits(block(h, ell, t, g, bits)))
    _require(total <= 2 ** (z - 1), "block budget exceeded")
    sides[1 - len(plan.blocks) % 2].extend(_powers(y - total, n - core - plan.X, plan.b, core))
    return _frame(core, *sides)


def construct(n, y):
    """Return a frame. Recount the output with verify_order.py."""
    if not __debug__:
        raise RuntimeError("use Python with assertions enabled")
    if type(n) is not int or n < 1:
        raise ValueError("use a positive number of points")
    if type(y) is not int or y <= n or (y - 1).bit_length() > n:
        raise ValueError("a T0 topology on n points needs n < count <= 2^n")
    z = y.bit_length() - 1
    if z + min(cap(z), y.bit_count() - 1) <= n:
        return short_order(n, y)
    return planned(n, y, find_plan(n, z))


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--points", type=int, required=True)
    parser.add_argument("--count", type=as_number, required=True)
    args = parser.parse_args()
    try:
        answer = construct(args.points, args.count)
    except ValueError as exc:
        parser.error(str(exc))
    json.dump(answer, sys.stdout, separators=(",", ":"))
    print()
