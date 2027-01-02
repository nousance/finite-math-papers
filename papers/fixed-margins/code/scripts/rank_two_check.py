"""Check an exact rank-two ball against small tables and the order-14 seed."""

import argparse
from collections import Counter, defaultdict
from itertools import combinations, permutations, product
from math import comb
import subprocess

from square_case import SEED


def run(binary, table):
    rows = "".join("".join(map(str, row)) + "\n" for row in table)
    return subprocess.check_output([binary], input=rows, text=True)


def check_pivots(binary, table, cells):
    """Compare the independent pivot search, down to column directions."""
    counts = {}
    for line in run(binary, table).splitlines():
        key, value = line.rsplit(" ", 1)
        if key in counts:
            raise ArithmeticError("duplicate pivot output")
        counts[key] = int(value)
    expected = {
        "rank one": sum(c for (a, b, i, j), c in cells.items() if b == 1),
        "rank two": sum(c for (a, b, i, j), c in cells.items() if b >= 2),
        "ball": sum(cells.values()),
        **{
            f"{k} column directions": sum(c for (a, b, i, j), c in cells.items() if b == k)
            for k in (2, 3, 4)
        },
    }
    del counts["independent pivot-row pairs"]
    if counts != expected:
        raise ArithmeticError(f"pivot mismatch {counts} vs {expected}")


def count(binary, table):
    output = run(binary, table)
    entries = {}
    for line in output.splitlines():
        a, b, i, j, weight = map(int, line.split())
        key = (a, b, i, j)
        if weight < 1 or key in entries:
            raise ArithmeticError("invalid output cell")
        entries[key] = weight
    return entries


def directions(rows):
    types = set()
    active = 0
    for row in rows:
        if any(row):
            active += 1
            types.add(min(row, tuple(-z for z in row)))
    return len(types), active


def brute(table, others):
    """Three independent rows would give a nonzero minor of order three."""
    result = Counter()
    for y in others:
        diff = [tuple(a-b for a, b in zip(row, other)) for row, other in zip(table, y)]
        # The last row and column are determined by zero margins.
        if any(
            u[i]*(v[j]*w[k]-v[k]*w[j]) - u[j]*(v[i]*w[k]-v[k]*w[i])
            + u[k]*(v[i]*w[j]-v[j]*w[i])
            for u, v, w in combinations(diff[:-1], 3)
            for i, j, k in combinations(range(len(table)-1), 3)
        ):
            continue
        a, i = directions(diff)
        b, j = directions(zip(*diff))
        result[a, b, i, j] += 1
    return result


def check_small(binary, pivot):
    tested = 0
    for n, d in ((1, 0), (2, 1), (3, 1), (4, 1), (4, 2), (5, 1)):
        rows = [row for row in product((0, 1), repeat=n) if sum(row) == d]
        space = [x for x in product(rows, repeat=n) if all(sum(col) == d for col in zip(*x))]
        for x in space:
            cells = count(binary, x)
            if pivot:
                check_pivots(pivot, x, cells)
            if cells != brute(x, space):
                raise ArithmeticError(f"wrong ball through {x}")
            tested += 1
    print(f"checked all direction and support counts at {tested} small centers")


def fillings(rows):
    """Fill columns one at a time, tracking the erased rows' residual weights."""
    states = {tuple(map(sum, rows)): 1}
    for col in zip(*rows):
        patterns = set(permutations(col))
        updated = defaultdict(int)
        for needed, count_here in states.items():
            for word in patterns:
                left = tuple(a-b for a, b in zip(needed, word))
                if min(left) >= 0:
                    updated[left] += count_here
        states = updated
    return states.get((0,)*len(rows), 0)


def exact_support(table, h):
    """Count changes touching exactly h rows by triangular inversion."""
    n = len(table)
    values = [1]
    for k in range(1, h+1):
        incidences = sum(fillings(rows) for rows in combinations(table, k))
        values.append(incidences - sum(comb(n-j, k-j)*c for j, c in enumerate(values)))
    return values


def both_sides(table, h):
    """If at most three lines on each side change, every touched line flips two bits."""
    result = 1
    for k in range(2, h+1):
        # Two changed entries per row and column on a k x k square.
        flips = [((0, 1),)*2] if k == 2 else [
            tuple(tuple(j for j in range(3) if j != omit) for omit in diag)
            for diag in permutations(range(3))
        ]
        good = {}
        for block in product(range(1 << k), repeat=k):
            total = 0
            for mask in flips:
                cells = [(i, j) for i, js in enumerate(mask) for j in js]
                # The flipped cells must form an alternating cycle.
                ones = [(i, j) for i, j in cells if block[i] >> j & 1]
                if len(ones) == len({i for i, j in ones}) == len({j for i, j in ones}) == k:
                    total += 1
            good[block] = total
        for js in combinations(range(len(table)), k):
            masks = [sum(row[j] << bit for bit, j in enumerate(js)) for row in table]
            result += sum(good[block] for block in combinations(masks, k))
    return result


def check_seed(binary, pivot):
    cells = count(binary, SEED)
    if pivot:
        check_pivots(pivot, SEED, cells)
        print('independent pivot and classification counts agree')
    column_table = tuple(zip(*SEED))
    # Different representatives in the cyclic case, and opposite orientation.
    shuffled = [tuple(reversed(row)) for row in column_table[::2] + column_table[1::2]]
    if count(binary, shuffled) != {(b, a, j, i): c for (a, b, i, j), c in cells.items()}:
        raise ArithmeticError("transpose/relabel check failed")
    classes = Counter()
    for (a, b, i, j), weight in cells.items():
        classes[a, b] += weight
    print("row directions, column directions, number of tables")
    for key, weight in sorted(classes.items()):
        print(*key, weight)
    total = sum(cells.values())
    rank_one = classes[1, 1]
    print(f"rank one {rank_one}, rank two {total-rank_one-1}, ball {total}")
    row_counts = exact_support(SEED, 3)
    column_counts = exact_support(column_table, 3)
    for h in (2, 3):
        rows = sum(row_counts[:h+1])
        cols = sum(column_counts[:h+1])
        both = both_sides(SEED, h)
        counts = [
            sum(c for (_, _, i, j), c in cells.items() if test(i, j))
            for test in (lambda i, j: i <= h, lambda i, j: j <= h, lambda i, j: max(i, j) <= h)
        ]
        if counts != [rows, cols, both]:
            raise ArithmeticError("erasure counts disagree")
        union = rows + cols - both
        ball = rank_one + 1 if h == 2 else total
        print(f"h={h} rows {rows}, columns {cols}, both {both}, union {union}, outside {ball-union}")
    if (total, rank_one) != (100620378, 14098):
        raise ArithmeticError("unexpected seed result")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("binary", help="path to the compiled rank_two program")
    parser.add_argument("--pivot", help="also compare the compiled pivot_check program")
    parser.add_argument("--small-only", action="store_true", help="skip the order-14 calculation")
    args = parser.parse_args()
    check_small(args.binary, args.pivot)
    if not args.small_only:
        check_seed(args.binary, args.pivot)
