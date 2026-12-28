"""Classify sharp and near-sharp systems by rational row reduction (Theorem 8.1)."""

from __future__ import annotations

from dataclasses import dataclass
from fractions import Fraction
from math import prod


@dataclass(frozen=True)
class Result:
    rank: int
    kind: str
    score: Fraction | None
    cutoff: Fraction
    pins: tuple[tuple[int, int], ...] = ()
    blocks: tuple[tuple[tuple[int, int], ...], ...] = ()


def classify(matrix, target, p=Fraction(1, 32)):
    """Classify Ax=b, where matrix is an iterable of rows and target is b.

    A score of None certifies a score strictly below cutoff, without computing
    the two probabilities. Pins and signed blocks use zero-based indices.
    In each block (j, sign) denotes x_j = sign times the free variable.
    A singleton is an inactive coordinate.
    """
    p = Fraction(p)
    if not 0 < p <= Fraction(1, 32):
        raise ValueError("the three cases require 0 < p <= 1/32")
    q = 1 - 2 * p
    alpha = q ** 2 + 2 * p ** 2
    c = alpha / q
    rows = [list(map(Fraction, row)) for row in matrix]
    target = list(map(Fraction, target))
    if len(target) != len(rows):
        raise ValueError("one target entry per row is required")
    n = len(rows[0]) if rows else 0
    if any(len(row) != n for row in rows):
        raise ValueError("ragged matrix")
    for row, b in zip(rows, target):
        row.append(b)
    pivots = []
    for column in range(n):
        r = len(pivots)
        j = next((j for j in range(r, len(rows)) if rows[j][column]), None)
        if j is None:
            continue
        rows[r], rows[j] = rows[j], rows[r]
        rows[r] = [v / rows[r][column] for v in rows[r]]
        for i, row in enumerate(rows):
            if i != r and row[column]:
                rows[i] = [u - row[column] * v for u, v in zip(row, rows[r])]
        pivots.append(column)

    k = len(pivots)
    if any(row[-1] for row in rows[k:]):
        return Result(k, "below", Fraction(0), c)
    free = sorted(set(range(n)) - set(pivots))
    blocks = {i: [(i, 1)] for i in free}
    pins = []
    for row, j in zip(rows, pivots):
        active = [i for i in free if row[i]]
        if not active:
            if abs(row[-1]) != 1:
                return Result(k, "below", Fraction(0), c)
            pins.append((j, int(row[-1])))
        elif len(active) == 1 and abs(row[active[0]]) == 1 and not row[-1]:
            i = active[0]
            blocks[i].append((j, int(-row[i])))
        else:
            return Result(k, "below", None, c)

    sizes = [len(block) for block in blocks.values() if len(block) > 1]
    score = c ** len(pins) * prod(alpha ** (j - 1) / (q ** j + 2 * p ** j) for j in sizes)
    if len(pins) == 0 and all(j == 2 for j in sizes):
        kind = "pairs"
    elif len(pins) == 0 and sizes.count(3) == 1 and max(sizes) == 3:
        kind = "triple"
    elif len(pins) == 1 and all(j == 2 for j in sizes):
        kind = "pin"
    else:
        kind = "below"
    return Result(k, kind, score, c, tuple(pins), tuple(map(tuple, blocks.values())))


if __name__ == "__main__":
    for label, matrix, target in [
        ("pairs", [[1, 1, 0, 0], [0, 0, 1, -1]], [0, 0]),
        ("triple", [[1, 1, 0], [0, 1, -1]], [0, 0]),
        ("pin", [[1, 1, 0], [0, 0, 1]], [0, -1]),
        ("other", [[1, 1, 1, 1]], [0]),
    ]:
        result = classify(matrix, target)
        answer = str(result.score) if result.score is not None else f"< {result.cutoff}"
        print(f"{label:8} {result.kind:8} {answer}")
