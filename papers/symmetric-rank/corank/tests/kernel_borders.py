"""Exact illustrations for replacing a dependent border and introducing multipliers.

Every matrix uses ordinary transposes. The integer samples of t demonstrate
the degeneration in §12. The specialization proof and its uniform height
bounds are not inferred from such samples.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product

from .switching import rank


def symmetric(n, values, diagonal=False):
    pairs = list((combinations_with_replacement if diagonal else combinations)(range(n), 2))
    for word in product(values, repeat=len(pairs)):
        a = [[0]*n for _ in range(n)]
        for (i, j), x in zip(pairs, word, strict=True):
            a[i][j] = a[j][i] = x
        yield a


def nullity(a):
    return len(a) - rank(a, None)


def bordered(rows, c):
    z = len(rows)
    return ([[0]*z + row for row in rows]
            + [[row[i] for row in rows] + list(b) for i, b in enumerate(c)])


def limiting_border():
    stats = Counter()
    for c in symmetric(3, (0, 1, 2, 4)):
        for t in (-2, -1, 1, 2, 3):
            # Here C is held fixed and the transfer concerns the border.
            old = [[4+t, 2, 0], [2, 1, 0]]
            assert rank(old, None) == 2 and nullity(bordered(old, c)) == 1
            stats["regular"] += 1
        # The limit imposes the first two zero conditions without
        # introducing a free vector supported only on the border.
        limiting = [[1, 0, 0], [0, 1, 0]]
        assert rank(limiting, None) == 2 and nullity(bordered(limiting, c)) == 1
        direct = [[4, 2, 0], [2, 1, 0]]
        assert rank(direct, None) == 1
        assert nullity(bordered(direct, c)) >= 1
        stats["limits"] += 1
        if nullity(bordered(direct[1:], c)) == 0:
            stats["deletion_loses_nullity"] += 1
    c = [[0, 1, 0], [1, 0, 1], [0, 1, 0]]
    assert nullity(bordered([[2, 1, 0]], c)) == 0
    assert stats["deletion_loses_nullity"] > 0
    return stats


def assignments():
    stats = Counter()
    for q in symmetric(3, (-1, 0, 1), diagonal=True):
        for x, y in product(range(-2, 3), repeat=2):
            # Substituting t=x*u+y*v, and retaining t with a multiplier
            # in the Hessian, have the same nullity.
            col = ((1, 0, x), (0, 1, y))
            small = [
                [sum(a[i]*q[i][j]*b[j] for i in range(3) for j in range(3))
                 for b in col] for a in col
            ]
            row = [-x, -y, 1]
            large = [v + [w] for v, w in zip(q, row, strict=True)] + [row + [0]]
            assert nullity(small) == nullity(large)
            assert rank(large[2:], None) == 2
            stats["multipliers"] += 1
            stats["nontrivial"] += int(nullity(small) > 0)
    return stats


def main():
    print("Limiting relation", dict(limiting_border()))
    print("Assignments", dict(assignments()))


if __name__ == "__main__":
    main()
