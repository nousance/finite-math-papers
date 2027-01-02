"""Compare the type-based count with direct enumeration and determinant minors."""

from collections import defaultdict
from itertools import combinations, product
import unittest

from rank_index import RankBall


def margins(x):
    return tuple(map(sum, x)), tuple(map(sum, zip(*x)))


def determinant(square):
    if len(square) == 1:
        return square[0][0]
    return sum(
        (-1)**j * value * determinant(tuple(row[:j] + row[j + 1:] for row in square[1:]))
        for j, value in enumerate(square[0])
    )


def distance(x, y):
    m, n = len(x), len(x[0])
    for size in range(min(m, n), 0, -1):
        for rows in combinations(range(m), size):
            for cols in combinations(range(n), size):
                minor = tuple(tuple(y[i][j] - x[i][j] for j in cols) for i in rows)
                if determinant(minor):
                    return size
    return 0


def tables(m, n):
    for bits in product((0, 1), repeat=m * n):
        yield tuple(bits[i:i + n] for i in range(0, m * n, n))


def matches(table, fixed):
    return all(table[i][j] == bit for (i, j), bit in fixed.items())


IDENTITY = ((1, 0, 0), (0, 1, 0), (0, 0, 1))
BLOCKS = ((0, 0, 1, 1), (0, 0, 1, 1), (1, 1, 0, 0), (1, 1, 0, 0))
CYCLE = ((0, 0, 1, 1), (0, 1, 0, 1), (1, 0, 1, 0), (1, 1, 0, 0))


class RankBallTest(unittest.TestCase):
    def test_every_small_center(self):
        for m, n in ((1, 3), (2, 3), (3, 3)):
            groups = defaultdict(list)
            for table in tables(m, n):
                groups[margins(table)].append(table)
            for group in groups.values():
                for x in group:
                    for fixed in ({}, {(0, 1): 1, (m - 1, n - 1): 0}):
                        ranks = [distance(x, y) for y in group if matches(y, fixed)]
                        expected = tuple(ranks.count(t) for t in range(min(m, n)))
                        self.assertEqual(RankBall(x, 100, fixed).counts(), expected, (x, fixed))

    def test_two_order_four_orbits(self):
        regular = [x for x in tables(4, 4) if margins(x) == margins(BLOCKS)]
        self.assertEqual(len(regular), 90)
        for x, expected in ((BLOCKS, (1, 25, 56, 8)), (CYCLE, (1, 16, 55, 18))):
            self.assertEqual(RankBall(x, 3).counts(), expected)
            for fixed in ({}, {(0, 1): 0, (2, 2): 1, (3, 0): 1}):
                ranks = [distance(x, y) for y in regular if matches(y, fixed)]
                for r in range(4):
                    histogram = tuple(ranks.count(t) for t in range(r + 1))
                    self.assertEqual(RankBall(x, r, fixed).counts(), histogram)

    def test_lexicographic_order(self):
        for x in (IDENTITY, BLOCKS[1:3], tuple(zip(*BLOCKS[1:3])), CYCLE[:3]):
            m, n = len(x), len(x[0])
            group = [y for y in tables(m, n) if margins(y) == margins(x)]
            for fixed in ({}, {(0, 1): 1}, {(m - 1, 0): 0, (0, n - 1): 1}):
                for r in range(min(m, n)):
                    ball = RankBall(x, r, fixed)
                    expected = sorted(y for y in group if matches(y, fixed) and distance(x, y) <= r)
                    self.assertEqual(ball.count(), len(expected))
                    for index, y in enumerate(expected):
                        self.assertEqual(ball.unrank(index), y)
                        self.assertEqual(ball.rank(y), index)
                    with self.assertRaises(IndexError):
                        ball.unrank(len(expected))

    def test_zero_radius_and_input_copies(self):
        center = [list(row) for row in IDENTITY]
        fixed = {(0, 0): 1}
        ball = RankBall(center, 0, fixed)
        center[0][0] = 0
        fixed[0, 0] = 0
        self.assertEqual(ball.counts(), (1,))
        self.assertEqual(ball.unrank(0), IDENTITY)
        self.assertEqual(ball.rank(IDENTITY), 0)
        self.assertEqual(RankBall(IDENTITY, 0, fixed).count(), 0)

    def test_forced_margins_and_empty_masked_ball(self):
        x = ((0, 0, 0), (1, 1, 1), (0, 0, 0))
        for table in (x, tuple(zip(*x))):
            ball = RankBall(table, 2)
            self.assertEqual(ball.counts(), (1, 0, 0))
            self.assertEqual(ball.rank(table), 0)
            self.assertEqual(ball.unrank(0), table)
            self.assertEqual(RankBall(table, 2, {(0, 0): 1}).counts(), (0, 0, 0))

    def test_invalid_input(self):
        for x in ((), ((),), ((1,), (0, 1)), ((0, 2),), ((0.0,),)):
            with self.assertRaises(ValueError):
                RankBall(x, 1)
        for radius in (-1, 1.5):
            with self.assertRaises(ValueError):
                RankBall(IDENTITY, radius)
        for fixed in ({(0, 0): -1}, {(-1, 0): 1}, {(0, 3): 0}):
            with self.assertRaises(ValueError):
                RankBall(IDENTITY, 1, fixed)
        ball = RankBall(IDENTITY, 1, {(0, 0): 1})
        with self.assertRaises(IndexError):
            ball.unrank(-1)
        with self.assertRaises(ValueError):
            ball.rank(BLOCKS)
        with self.assertRaises(ValueError):
            ball.rank((IDENTITY[0],) * 3)
        with self.assertRaises(ValueError):
            ball.rank(IDENTITY[::-1])
        with self.assertRaises(ValueError):
            RankBall(IDENTITY, 1).rank(IDENTITY[1:] + IDENTITY[:1])


if __name__ == "__main__":
    unittest.main()
