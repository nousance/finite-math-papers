"""Short one-sided levels for the last digits of a prescribed count.

Run with no arguments to check every stored witness. With --exhaustive
also check the unique missing nine-bit value. --generate prints a fresh
witness table on stdout, without overwriting the one used by the constructor.
"""

from __future__ import annotations

import argparse
import json
from collections import defaultdict
from functools import lru_cache
from pathlib import Path


def cap(width):
    if not width:
        return 0
    blocks, last = divmod(width - 1, 9)
    return 4 * blocks + (1, 2, 2, 3, 3, 4, 4, 4, 5)[last]


def local_cost(width, value):
    """Width 10 is used only with 507 and 1019."""
    if width == 10 and value not in (507, 1019):
        raise ValueError("the tenth bit is used only after 507")
    if width == 9 and value == 507:
        return 5
    return min(cap(width), 4)


@lru_cache(maxsize=1)
def witnesses():
    return json.loads(Path(__file__).with_suffix(".json").read_text())


def _local(width, value, points, place):
    """Realise one chunk, possibly using extra points up to its binary weight."""
    while value:
        if points < value.bit_count() and points == local_cost(width, value):
            if width != 9 or value != 507:
                rows = witnesses()[str(width)][str(value)]
                yield [((row + 1) << place) - 1 for row in rows]
                return
        # Split off the lowest nonzero digit. The rest starts one place higher.
        step = (value & -value).bit_length()
        yield [(1 << (place + step - 1)) - 1]
        points -= 1
        place += step
        width -= step
        value >>= step


def compressed(width, value, points, place=0):
    """Yield levels farthest first, contributing exactly value * 2^place.

    Every mask includes the first 'place' core points, and uses at most
    'width' more points. The number of points refers to the levels only.
    """
    weight = value.bit_count()
    if width < 0 or place < 0 or value < 0 or value.bit_length() > width:
        raise ValueError("bad window")
    if not min(cap(width), weight) <= points <= weight:
        raise ValueError("point budget outside guaranteed interval")
    save = weight - points
    while value:
        size = width if width <= 9 else 9 + int(value & 511 == 507)
        word = value % (1 << size)
        used = word.bit_count()
        saving = min(save, max(0, used - local_cost(size, word)))
        yield from _local(size, word, used - saving, place)
        save -= saving
        place += size
        width -= size
        value >>= size
    if save:
        raise ArithmeticError("failed to realise the requested saving")


def _required():
    for width in range(1, 11):
        for value in ((507, 1019) if width == 10 else range(1 << width)):
            points = local_cost(width, value)
            if value.bit_count() > points and (width, value) != (9, 507):
                yield width, value, points


def one_levels(points, width, limit):
    """Enumerate column multisets, carrying every subset contribution."""
    colors = 1 << points
    hits = [[s for s in range(1, colors) if s & c == s] for c in range(colors)]
    weights = [1] * colors
    columns = []

    def visit(first, value):
        yield len(columns), value, columns
        if len(columns) == width:
            return
        for color in range(first, colors):
            inc = sum(weights[s] for s in hits[color])
            if value + inc >= limit:
                continue
            for s in hits[color]:
                weights[s] *= 2
            columns.append(color)
            yield from visit(color, value + inc)
            columns.pop()
            for s in hits[color]:
                weights[s] //= 2

    yield from visit(0, colors - 1)


def generate():
    result = defaultdict(dict)
    for points in range(2, 5):
        missing = {(w, v) for w, v, k in _required() if k == points}
        width = max(w for w, _ in missing)
        for w, value, cols in one_levels(points, width, 1 << width):
            if (w, value) in missing:
                result[str(w)][str(value)] = [
                    sum(1 << j for j, c in enumerate(cols) if (c >> i) & 1)
                    for i in range(points)
                ]
                missing.remove((w, value))
                if not missing:
                    break
        if missing:
            raise ArithmeticError(f"missing {missing}")
    return result


def check():
    """Direct intersections, independent of the generation algorithm."""
    total = 0
    for width, value, points in _required():
        rows = witnesses()[str(width)][str(value)]
        if len(rows) != points or any(type(x) is not int or not 0 <= x < 1 << width for x in rows):
            raise ValueError(f"bad masks at {width}, {value}")
        count = 0
        for subset in range(1, 1 << points):
            mask = (1 << width) - 1
            for i, row in enumerate(rows):
                if subset >> i & 1:
                    mask &= row
            count += 1 << mask.bit_count()
        if count != value:
            raise ArithmeticError(f"witness at {width}, {value} gives {count}")
        total += 1
    print(f"{total} level witnesses checked by direct intersection")


def exhaustive():
    """All arrangements of at most four points on one side of a nine-point core."""
    values = defaultdict(set)
    values[9, 0].add(0)
    for points in range(1, 5):
        for w, value, _ in one_levels(points, 9, 512):
            values[w, points].add(value)
        # Split after the farthest level. Its union uses h points. Every
        # nearer mask includes that union, contributing a factor 2^h.
        for w in range(10):
            for k in range(1, points):
                for h in range(w + 1):
                    values[w, points].update(
                        a + (b << h)
                        for a in values[h, k] for b in values[w - h, points - k]
                        if a + (b << h) < 512
                    )
    missing = set(range(512)).difference(*(values[9, k] for k in range(5)))
    if missing != {507}:
        raise ArithmeticError(f"unexpected omissions {missing}")
    print("only 507 is missing with at most four points on one side")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--exhaustive", action="store_true")
    parser.add_argument("--generate", action="store_true")
    args = parser.parse_args()
    if args.generate:
        print(json.dumps(generate(), sort_keys=True, separators=(",", ":")))
    else:
        check()
        if args.exhaustive:
            exhaustive()
