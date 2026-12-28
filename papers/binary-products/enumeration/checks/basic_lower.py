"""An 18-by-14 basic rank-six example with binary rank exactly twelve."""

from collections import Counter, defaultdict
from itertools import combinations, product


def rank(rows):
    basis = {}
    for v in rows:
        for i, u in basis.items():
            if v[i]:
                v = tuple(u[i]*x-v[i]*y for x, y in zip(v, u, strict=True))
        if any(v):
            i = next(j for j, x in enumerate(v) if x)
            basis[i] = v
    return len(basis)


def side_example():
    """The level-two 18 by 20 sign construction, after one border reduction."""
    signs = [tuple(v[j] for j in range(5) for _ in range(4))
             for v in ((1, *x) for x in product((1, -1), repeat=4))]
    signs += [tuple(pair[k] for _ in range(5) for pair in product((1, -1), repeat=2))
              for k in range(2)]
    assert rank(signs) == 7
    assert all(x == 1 for x in signs[0]) and all(v[0] == 1 for v in signs)
    bits = [tuple(int(x < 0) for x in v[1:]) for v in signs[1:]]
    assert rank(bits) == 6
    for side, size in ((bits, 17), (list(zip(*bits, strict=True)), 19)):
        assert len(side) == len(set(side)) == size and all(map(any, side))


def example():
    # A row specifies two members of a three-element set and a bit.
    # Six tests ask for equality with one of the two members. The seventh is constant.
    points = list(product(range(3), range(3), range(2)))
    board = []
    for i, j, t in points:
        tests = [i == k for k in range(3)] + [j == k for k in range(3)] + [False]
        board.append(tuple(int(t ^ x == s) for s in range(2) for x in tests))
    columns = list(zip(*board, strict=True))
    assert len(set(board)) == 18 and len(set(columns)) == 14
    assert all(sum(v) == 7 for v in board) and all(sum(v) == 9 for v in columns)
    assert rank(board) == 6
    # Splitting the first three tests from the rest gives six rectangles per part.
    used = set()
    for side, indices in ((0, range(3)), (1, range(3, 7))):
        for k, t in product(range(3), range(2)):
            rows = [i for i, pt in enumerate(points) if pt[side] == k and pt[2] == t]
            cols = [c for c in range(14) if c % 7 in indices and board[rows[0]][c]]
            assert rows and cols
            for cell in product(rows, cols):
                assert cell not in used
                used.add(cell)
    assert used == {(i, j) for i, v in enumerate(board) for j, x in enumerate(v) if x}
    return board


def rectangles(board):
    # Only areas at least eight enter the packing test.
    masks = [sum(x << j for j, x in enumerate(v)) for v in board]
    by_area = defaultdict(list)
    for y in range(1, 1 << 14):
        rows = sum(1 << i for i, v in enumerate(masks) if v & y == y)
        volume = rows.bit_count()*y.bit_count()
        assert volume <= 12 and volume != 11
        if volume < 8:
            continue
        if volume == 12:
            tests = {j % 7 for j in range(14) if y >> j & 1}
            if y.bit_count() == 3:
                assert 6 in tests
            if y.bit_count() == 4:
                assert tests in ({0, 1, 2, 6}, {3, 4, 5, 6})
        x = rows
        while x:
            area = x.bit_count()*y.bit_count()
            if area >= 8:
                by_area[area].append(sum(y << (14*i) for i in range(18) if x >> i & 1))
            x = (x-1) & rows
    assert {k: len(v) for k, v in by_area.items()} == {8: 810, 9: 206, 10: 198, 12: 54}
    return by_area


def packing(by_area):
    # Eleven rectangles of total area 126 must contain at least eight of area twelve.
    counts = Counter()

    def visit(options, used, n):
        counts[n] += 1
        if n == 8:
            tens = [t for t in by_area[10] if not t & used]
            assert all((x & y) or (x & z) or (y & z) for x, y, z in combinations(tens, 3))
        if n == 9:
            assert not options
            assert all(x & used for k in (8, 9, 10) for x in by_area[k])
        for i, x in enumerate(options):
            visit([y for y in options[i+1:] if not x & y], used | x, n+1)

    visit(by_area[12], 0, 0)
    assert (counts[8], counts[9], counts[10]) == (498, 16, 0)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("The finite check requires assertions")
    side_example()
    print("Size example: a basic 17 by 19 board of real rank 6")
    packing(rectangles(example()))
    print("Lower example: real rank 6, 126 ones, partition into 12 rectangles")
    print("Area-12 packings of sizes 8, 9, 10: 498, 16, 0. No partition into 11.")
