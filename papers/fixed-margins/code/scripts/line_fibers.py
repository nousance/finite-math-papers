"""Count the union of two-line or three-line fillings through one regular table.

Read one JSON object with bit strings in 'rows' (square_case.py) or 'table'
(regular.py with --rank or --loopless). Indices in the output start at zero.
With h=2, optionally count every neighbor of difference rank at most one.
"""

from __future__ import annotations

import argparse
from collections import Counter
from functools import lru_cache
from itertools import combinations
import json
from math import comb
import sys

from regular import check_regular


def three_lines(singles: int, doubles: int) -> int:
    """Count balanced fillings with these numbers of sums one and two."""
    if singles < 0 or doubles < 0:
        raise ValueError("column counts must be nonnegative")
    delta, remainder = divmod(singles - doubles, 3)
    if remainder:
        return 0
    # If b double columns omit the first line, a=b+delta singletons use it.
    # Of the remaining mixed positions the other lines each take half.
    total = 0
    for b in range(max(0, -delta), min(doubles, singles-delta)+1):
        a = b + delta
        rest = singles + doubles - a - b
        total += comb(singles, a) * comb(doubles, b) * comb(rest, rest//2)
    return total


def rank_one_size(table) -> int:
    """Count the full real-rank-one ball, including the center.

    A nonzero ternary rank-one change is an outer product of signed supports.
    Keep counts by row-sign balance and the two masks of compatible column
    positions. Merging equal states can help, but the worst case is exponential.
    """
    check_regular(table)
    if len(table) > len(table[0]):
        table = list(zip(*table))
    all_bits = (1 << len(table[0])) - 1
    states = Counter({(0, all_bits, all_bits): 1})
    for i, row in enumerate(table):
        ones = sum(bit << j for j, bit in enumerate(row))
        left = len(table) - 1 - i
        new = Counter()
        for (balance, p, q), mult in states.items():
            if abs(balance) <= left:
                new[balance, p, q] += mult
            for sign, mask in ((1, ones), (-1, all_bits ^ ones)):
                a, b = p & mask, q & ~mask
                if a and b and abs(balance + sign) <= left:
                    new[balance + sign, a, b] += mult
        states = new
    total = 0
    for (_, p, q), mult in states.items():
        if p == all_bits:  # Empty support, excluded from the signed count.
            continue
        u, v = p.bit_count(), q.bit_count()
        total += mult * (comb(u+v, u) - 1)
    # Flipping both signs represents the same change twice.
    pairs, rem = divmod(total, 2)
    if rem:
        raise ArithmeticError("unpaired rank-one changes")
    return pairs + 1


def one_side(lines, h: int):
    """Return the number of nontrivial one-side changes and the shared part."""
    masks = [sum(bit << j for j, bit in enumerate(line)) for line in lines]
    best = 0
    winner = None
    pair_only = 0
    shared = 0
    distance = {}
    for i, j in combinations(range(len(lines)), 2):
        t = (masks[i] ^ masks[j]).bit_count() // 2
        ways = comb(2*t, t)
        pair_only += ways - 1
        shared += t*t  # Checkerboard switches.
        if h == 2 and ways > best:
            best, winner = ways, (i, j)
        if h == 3:
            distance[i, j] = t

    changes = pair_only
    if h == 3:
        # Each two-line change occurs in len(lines)-2 triples.
        changes -= (len(lines)-2) * pair_only
        cached = lru_cache(maxsize=None)(three_lines)
        for i, j, k in combinations(range(len(lines)), 3):
            x, y, z = masks[i], masks[j], masks[k]
            singles = ((x ^ y ^ z) & ~(x & y & z)).bit_count()
            mixed = distance[i, j] + distance[j, k] + distance[i, k]
            doubles = mixed - singles
            ways = cached(*sorted((singles, doubles)))
            changes += ways - 1
            if ways > best:
                best, winner = ways, (i, j, k)
            # Two orientations of the alternating six-cycle.
            shared += 2 * distance[i, j] * distance[j, k] * distance[i, k]
    return changes, shared, {"index": winner, "fillings": best}


def counts(table, h: int):
    """Include the original table once in each union and in the intersection."""
    check_regular(table)
    if h not in (2, 3) or h > min(len(table), len(table[0])):
        raise ValueError("use h=2 or h=3, no larger than either dimension")
    rows, overlap, best_rows = one_side(table, h)
    columns, other_overlap, best_cols = one_side(list(zip(*table)), h)
    if overlap != other_overlap:
        raise ArithmeticError("different overlap counts on the two sides")
    return {
        "h": h,
        "row_union": rows + 1,
        "column_union": columns + 1,
        "intersection": overlap + 1,
        "either_union": rows + columns - overlap + 1,
        "largest_row_fiber": best_rows,
        "largest_column_fiber": best_cols,
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("h", type=int, choices=(2, 3))
    parser.add_argument(
        "--rank-one", action="store_true",
        help="add the full rank-one count at h=2 (can take exponential space)",
    )
    args = parser.parse_args()
    if args.rank_one and args.h != 2:
        parser.error("--rank-one requires h=2")
    try:
        data = json.load(sys.stdin)
        lines = data.get("rows", data.get("table")) if isinstance(data, dict) else None
        if not isinstance(lines, list) or any(not isinstance(line, str) for line in lines):
            raise ValueError("expected an array of bit strings in rows or table")
        if any(set(line) - {"0", "1"} for line in lines):
            raise ValueError("each line must be a binary string")
        table = [bytes(map(int, line)) for line in lines]
        result = counts(table, args.h)
        if args.rank_one:
            result["rank_one_ball"] = rank_one_size(table)
        print(json.dumps(result, indent=2))
    except ValueError as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
