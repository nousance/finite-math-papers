"""Check exact erasure counts against enumeration of fillings and whole tables."""

from collections import Counter
from itertools import combinations, product
import unittest

from line_fibers import counts, rank_one_size, three_lines
from rank_balls import difference_rank, tables
from square_case import SEED


def row_space(m, n, d):
    rows = [bytes(int(j in ones) for j in range(n)) for ones in combinations(range(n), d)]
    return [x for x in product(rows, repeat=m) if all(n*sum(c) == m*d for c in zip(*x))]


def check_against_enumeration(case, space, centers):
    for x in centers:
        m, n = len(x), len(x[0])
        ball = sum(difference_rank(x, y) <= 1 for y in space)
        case.assertEqual(rank_one_size(x), ball)
        case.assertEqual(rank_one_size(list(zip(*x))), ball)
        close = Counter(
            (
                sum(a != b for a, b in zip(x, y)),
                sum(a != b for a, b in zip(zip(*x), zip(*y))),
            )
            for y in space
        )
        for h in (2, 3):
            result = counts(x, h)
            for key, test in (
                ("row_union", lambda dr, dc: dr <= h),
                ("column_union", lambda dr, dc: dc <= h),
                ("intersection", lambda dr, dc: max(dr, dc) <= h),
                ("either_union", lambda dr, dc: min(dr, dc) <= h),
            ):
                case.assertEqual(result[key], sum(v for k, v in close.items() if test(*k)))
            for side, lines in (("row", m), ("column", n)):
                def outside(y, erased):
                    rows = y if side == "row" else zip(*y)
                    return tuple(a for i, a in enumerate(rows) if i not in erased)

                expected = {}
                for erased in combinations(range(lines), h):
                    visible = outside(x, erased)
                    expected[erased] = sum(outside(y, erased) == visible for y in space)
                best = result[f"largest_{side}_fiber"]
                case.assertEqual(best["fillings"], max(expected.values()))
                case.assertEqual(best["fillings"], expected[best["index"]])


class FiberTests(unittest.TestCase):
    def test_ternary_choices(self):
        for total in range(9):
            for singles in range(total+1):
                ways = 0
                for choice in product(range(3), repeat=total):
                    scores = [0, 0, 0]
                    for j, i in enumerate(choice):
                        scores[i] += 1 if j < singles else -1
                    ways += scores[0] == scores[1] == scores[2]
                self.assertEqual(three_lines(singles, total-singles), ways)

    def test_all_small_squares(self):
        for n in (3, 4):
            for d in range(1, n):
                space = tables(n, d)
                check_against_enumeration(self, space, space)

    def test_rectangles(self):
        space = row_space(3, 6, 2)
        check_against_enumeration(self, space, space)
        space = row_space(6, 4, 2)
        check_against_enumeration(self, space, space[::190])

    def test_two_blocks(self):
        # Each half supplies any equal-size subset. Rows and columns are independent.
        from math import comb
        for k in (1, 2, 3, 4, 10):
            table = [bytes([1]*k + [0]*k)]*k + [bytes([0]*k + [1]*k)]*k
            self.assertEqual(rank_one_size(table), 1 + (comb(2*k, k)-1)**2)

    def test_paper_example(self):
        self.assertEqual(counts(SEED, 3)["either_union"], 20_635_871)
        self.assertEqual(counts(SEED, 3)["largest_row_fiber"]["fillings"], 272_160)
        original = [SEED[i] for i in (0, 2, 13)]
        totals = Counter(map(sum, zip(*original)))
        self.assertEqual(three_lines(totals[1], totals[2]), 4_653)

    def test_inputs(self):
        for x, h in (([], 2), (SEED, 1), (SEED, 4), (SEED[:-1], 3), ([[0, 1], [1, 0]], 3)):
            with self.assertRaises(ValueError):
                counts(x, h)
        with self.assertRaises(ValueError):
            three_lines(-1, 2)


if __name__ == "__main__":
    unittest.main()
