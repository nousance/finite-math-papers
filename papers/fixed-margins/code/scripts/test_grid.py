"""Finite checks on the pivot choices and recovery in Section 11, over small prime fields."""

from functools import lru_cache
from itertools import combinations, product
import unittest


@lru_cache(maxsize=10000)
def determinant(square):
    if not square:
        return 1
    return sum(
        (-1)**j * x * determinant(tuple(row[:j] + row[j + 1:] for row in square[1:]))
        for j, x in enumerate(square[0]) if x
    )


def minor(table, rows, columns):
    return tuple(tuple(table[i][j] for j in columns) for i in rows)


@lru_cache(maxsize=25000)
def pivots(table, x, y, prime):
    for r in range(min(x, y), -1, -1):
        for rows in combinations(range(x), r):
            for columns in combinations(range(y), r):
                if determinant(minor(table, rows, columns)) % prime:
                    return rows, columns
    raise AssertionError("no empty pivot")


def check_step(table, x, y, prime):
    m, n = len(table), len(table[0])
    I, J = pivots(table, x, y, prime)
    R = len(I)
    S = len(pivots(table, m, n, prime)[0])
    a = len(pivots(table, m, y, prime)[0]) - R
    b = len(pivots(table, x, n, prime)[0]) - R
    gamma = S - R - a - b
    if gamma < 0:
        raise AssertionError("negative mixed increment")
    # Require the extension to use exactly the stated numbers of new lines.
    extensions = (
        (ii, jj) for ii in combinations(range(m), S)
        if set(I).issubset(ii) and sum(i >= x for i in ii) == a + gamma
        for jj in combinations(range(n), S)
        if set(J).issubset(jj) and sum(j >= y for j in jj) == b + gamma
        if determinant(minor(table, ii, jj)) % prime
    )
    ii, jj = next(extensions)
    square = minor(table, ii, jj)
    inv_det = pow(determinant(square), -1, prime)
    # The only entries available are the old rectangle, the new corner and
    # the pivot strips. Recover the corner independently from just the strips.
    for i in range(m):
        for j in range(n):
            if (i < x and j < y) or i in ii or j in jj:
                continue
            bordered = tuple(row + (table[t][j],) for t, row in zip(ii, square))
            bordered += (tuple(table[i][t] for t in jj) + (0,),)
            value = -determinant(bordered) * inv_det % prime
            if value != table[i][j]:
                raise AssertionError("failed reconstruction")
    return gamma


class PivotTests(unittest.TestCase):
    def test_block_letters(self):
        # Section 11.1 uses only an implication. A small scalar product of
        # encoded letters need not imply that the whole corner is binary.
        width, prime = 2, 67
        weights = [1 << i for i in range(width)]
        blocks = list(product(tuple(product((0, 1), repeat=2)), repeat=width))
        self.assertEqual(len({tuple(a + 2 * b for a, b in zip(*u)) for u in blocks}), 16)
        missed = 0
        for v in blocks:
            if not determinant(v):
                continue
            for rows, columns in product(blocks, repeat=2):
                def pair(y, x):
                    return sum(y[i] * v[i][j] * x[j] for i in range(2) for j in range(2)) % prime
                corner = [[pair(y, x) for x in columns] for y in rows]
                scalar = pair(*(tuple(a + 2 * b for a, b in zip(*block))
                                for block in (rows, columns)))
                self.assertEqual(scalar, sum(
                    weights[i] * weights[j] * x
                    for i, row in enumerate(corner) for j, x in enumerate(row)
                ) % prime)
                binary = all(x in (0, 1) for row in corner for x in row)
                if binary:
                    self.assertLessEqual(scalar, (2**width - 1)**2)
                elif scalar <= (2**width - 1)**2:
                    missed += 1
        self.assertGreater(missed, 0)

    def test_binary_grids(self):
        totals = 0
        for bits in product((0, 1), repeat=9):
            table = tuple(bits[i:i + 3] for i in (0, 3, 6))
            for prime in (2, 3, 5):
                mixed = 0
                for m in range(1, 4):
                    for n in range(1, 4):
                        cell = tuple(row[:n] for row in table[:m])
                        for x, y in product(range(m), range(n)):
                            value = check_step(cell, x, y, prime)
                            totals += 1
                            if (x, y) == (m - 1, n - 1):
                                mixed += value
                self.assertEqual(mixed, len(pivots(table, 3, 3, prime)[0]))
        self.assertEqual(totals, 55296)


if __name__ == "__main__":
    unittest.main()
