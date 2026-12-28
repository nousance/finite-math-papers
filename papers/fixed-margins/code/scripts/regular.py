"""Construct binary tables by Lemma 12.1 and raise their real rank by Lemma 2.1."""

from __future__ import annotations

import argparse
from collections import Counter, deque
from fractions import Fraction
from itertools import combinations
import json
from math import gcd
from typing import NamedTuple


class Row(NamedTuple):
    values: bytes  # bytes 0 and 1, not ASCII digits
    copies: int


def cyclic(height: int, columns: list[int]):
    rows = [bytearray(len(columns)) for _ in range(height)]
    cursor = 0
    for j, amount in enumerate(columns):
        for _ in range(amount):
            rows[cursor][j] = 1
            cursor = (cursor + 1) % height
    return map(bytes, rows)


def _split(height: int, degree: int, targets: list[int]) -> tuple[int, list[int]]:
    """Smallest c for which c rows can leave even, feasible remainders."""
    # Allowed values run in steps of two from low[j] to high[j].
    for c in range(height % 2, height + 1, 2):
        low = [max(x % 2, x - height + c) for x in targets]
        high = [min(x, c - (c - x) % 2) for x in targets]
        if sum(low) <= c * degree <= sum(high):
            break
    # Choose nearest to proportional, with ties up, then correct the total.
    chosen = [
        a + 2 * ((c * x - a * height + height) // (2 * height))
        for a, x in zip(low, targets)
    ]
    if any(not a <= r <= b for a, r, b in zip(low, chosen, high)):
        raise ArithmeticError("nearest point not admissible")
    delta = c * degree - sum(chosen)
    for j, r in enumerate(chosen):
        if not delta:
            break
        step = max(low[j] - r, min(delta, high[j] - r))
        chosen[j] += step
        delta -= step
    if delta:
        raise ArithmeticError("insufficient capacity for balanced rounding")
    return c, chosen


def complete(height: int, degree: int, columns: list[int]) -> list[Row]:
    """Fill all feasible column totals with rows of a common weight."""
    n = len(columns)
    if type(height) is not int or type(degree) is not int or height < 1 or not 0 < degree < n:
        raise ValueError("positive height and a nonconstant row required")
    if (any(type(v) is not int or not 0 <= v <= height for v in columns)
            or sum(columns) != height * degree):
        raise ValueError("invalid column totals")
    size, copies, counts = height, 1, Counter()
    targets = columns
    while size:
        c, chosen = _split(size, degree, targets)
        if c:
            for row in cyclic(c, chosen):
                counts[row] += copies
        targets = [(x - r) // 2 for x, r in zip(targets, chosen)]
        size = (size - c) // 2
        copies *= 2
    return [Row(row, count) for row, count in counts.items()]


def regular(m: int, n: int, degree: int) -> list[Row]:
    """Repeated rows of a regular m-by-n table, via the reduced denominator."""
    if any(type(v) is not int for v in (m, n, degree)) or not 0 < degree < n or m < 1:
        raise ValueError("positive dimensions and a nonconstant row required")
    if m * degree % n:
        raise ValueError("nonintegral column sum")
    factor = gcd(degree, n)
    b, a = n // factor, degree // factor
    return [
        Row(row.values * factor, row.copies * (m // b))
        for row in complete(b, a, [a] * b)
    ]


def expand(rows: list[Row]) -> list[bytes]:
    return [values for values, copies in rows for _ in range(copies)]


def signatures(rows):
    """Return rank and the values at each coordinate of a rational null-space basis."""
    A = [list(map(Fraction, row)) for row in rows]
    width = len(A[0])
    pivots = []
    for j in range(width):
        i = len(pivots)
        pivot = next((p for p in range(i, len(A)) if A[p][j]), None)
        if pivot is None:
            continue
        A[pivot], A[i] = A[i], A[pivot]
        divisor = A[i][j]
        A[i] = [x / divisor for x in A[i]]
        for p in range(len(A)):
            if p != i and (scale := A[p][j]):
                A[p] = [x - scale * y for x, y in zip(A[p], A[i])]
        pivots.append(j)
    free = [j for j in range(width) if j not in pivots]
    values = [None] * width
    for j in free:
        values[j] = tuple(int(j == f) for f in free)
    for i, j in enumerate(pivots):
        values[j] = tuple(-A[i][f] for f in free)
    return len(pivots), values


def check_regular(table):
    if not table or not table[0] or any(len(row) != len(table[0]) for row in table):
        raise ValueError("nonempty rectangular table required")
    if (any(x not in (0, 1) for row in table for x in row)
            or len(set(map(sum, table))) != 1 or len(set(map(sum, zip(*table)))) != 1
            or not 0 < sum(table[0]) < len(table[0])):
        raise ValueError("nonconstant binary table with constant line sums required")


def switch(table: list[bytes], move: tuple[int, int, int, int]) -> list[bytes]:
    i, j, a, b = move
    if (table[i][a], table[i][b], table[j][a], table[j][b]) != (1, 0, 0, 1):
        raise ValueError("not a checkerboard in the specified order")
    result = table.copy()
    for index in (i, j):
        row = bytearray(table[index])
        row[a], row[b] = row[b], row[a]
        result[index] = bytes(row)
    return result


def raising_move(table, left, right):
    for i, j in combinations(range(len(table)), 2):
        if left[i] == left[j]:
            continue
        pos = [a for a, (x, y) in enumerate(zip(table[i], table[j])) if x > y]
        neg = [a for a, (x, y) in enumerate(zip(table[i], table[j])) if x < y]
        if not pos or not neg:
            continue
        # If any signatures differ across the two lists, an end of this first pair works.
        for a in pos:
            if right[a] != right[neg[0]]:
                return i, j, a, neg[0]
        for b in neg:
            if right[pos[0]] != right[b]:
                return i, j, pos[0], b
    raise ValueError("no raising switch, check the 4-by-4 exception")


def raise_to(table: list[bytes], target: int):
    """Return the resulting table and a shortest list of switches, with zero-based indices."""
    check_regular(table)
    rank, right = signatures(table)
    if type(target) is not int or not rank <= target <= min(len(table), len(table[0])):
        raise ValueError(f"target must be at least the starting rank {rank} and fit both sides")
    moves = []
    while rank < target:
        _, left = signatures(zip(*table))
        move = raising_move(table, left, right)
        table = switch(table, move)
        moves.append(move)
        new_rank, right = signatures(table)
        if new_rank != rank + 1:
            raise ArithmeticError("switch did not increase rank by one")
        rank = new_rank
    return table, moves


def zero_diagonal(table: list[bytes]) -> list[int]:
    """Column permutation from augmenting paths in the graph of zero entries."""
    check_regular(table)
    n = len(table)
    if n != len(table[0]):
        raise ValueError("a square is required")
    chosen, owner = [-1] * n, [-1] * n
    for start in range(n):
        queue, via = deque([start]), {}
        while queue:
            row = queue.popleft()
            for j, bit in enumerate(table[row]):
                if bit or j in via:
                    continue
                via[j] = row
                if owner[j] == -1:
                    while j != -1:
                        i = via[j]
                        owner[j] = i
                        chosen[i], j = j, chosen[i]
                    break
                queue.append(owner[j])
            else:
                continue
            break
        else:
            raise ArithmeticError("no perfect matching in the zero positions")
    return chosen


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("rows", type=int)
    parser.add_argument("columns", type=int)
    parser.add_argument("degree", type=int, help="ones in each row")
    parser.add_argument("--rank", type=int, help="raise the constructed rank to this value")
    parser.add_argument("--loopless", action="store_true", help="permute the final columns")
    args = parser.parse_args()
    try:
        seed = regular(args.rows, args.columns, args.degree)
        result = {
            "seed": [{"row": "".join(map(str, bits)), "copies": count} for bits, count in seed],
            "rank_upper_bound": len(seed),
        }
        if args.rank is not None or args.loopless:
            table = expand(seed)
            if args.rank is not None:
                table, result["switches"] = raise_to(table, args.rank)
                result["rank"] = args.rank
            if args.loopless:
                order = zero_diagonal(table)
                result["column_order"] = order
                table = [bytes(row[j] for j in order) for row in table]
            result["table"] = ["".join(map(str, row)) for row in table]
    except ValueError as error:
        parser.error(str(error))
    print(json.dumps(result, indent=2))


if __name__ == "__main__":
    main()
