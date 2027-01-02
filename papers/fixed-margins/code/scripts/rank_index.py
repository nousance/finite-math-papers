"""Count and index binary tables near a center in real rank.

A reference implementation for small examples. The number of possible row and
column types is exponential in the radius. See README.md for costs and examples.
"""

from collections import defaultdict
from collections.abc import Iterable, Mapping
from itertools import combinations, product
from math import gcd

Table = tuple[tuple[int, ...], ...]
Cell = tuple[int, int]
Mask = Mapping[Cell, int]


def _bit(value: int) -> int:
    if not isinstance(value, int) or value not in (0, 1):
        raise ValueError("entries must be integer bits")
    return int(value)


def _table(rows: Iterable[Iterable[int]]) -> Table:
    table = tuple(tuple(_bit(x) for x in row) for row in rows)
    if not table or not table[0] or any(len(row) != len(table[0]) for row in table):
        raise ValueError("a nonempty rectangular table is required")
    return table


def _rank(rows: Table) -> int:
    """Exact elimination over the rationals, which gives the real rank here."""
    pivots = {}
    for row in rows:
        for j in range(len(row)):
            if not row[j]:
                continue
            if j not in pivots:
                pivots[j] = row
                break
            pivot = pivots[j]
            row = tuple(pivot[j] * x - row[j] * y for x, y in zip(row, pivot))
            divisor = gcd(*row)
            if divisor > 1:
                row = tuple(x // divisor for x in row)
    return len(pivots)


def _threshold(center: Table) -> int:
    """Smallest k for which no k-by-k submatrix is constant."""
    m, n = len(center), len(center[0])
    for k in range(1, min(m, n) + 1):
        for indices in combinations(range(m), k):
            counts = [0, 0]
            for j in range(n):
                bit = center[indices[0]][j]
                if all(center[i][j] == bit for i in indices):
                    counts[bit] += 1
            if max(counts) >= k:
                break
        else:
            return k
    return min(m, n) + 1


def _sizes(length: int, classes: int):
    """Stream the ordered positive class sizes with the specified total."""
    for cuts in combinations(range(1, length), classes - 1):
        yield tuple(b - a for a, b in zip((0,) + cuts, cuts + (length,)))


def _patterns(row_sizes, col_sizes, radius):
    """Stream distinct-row, distinct-column ternary patterns with zero margins.

    Column labels will be assigned by first use. With these labels fixed,
    strictly increasing pattern rows give the unique order of the row labels.
    """
    width = len(col_sizes)

    def build(rows, sums, remaining):
        size = row_sizes[len(rows)]
        if size == remaining:
            # The last row is forced by the weighted column sums. Its own
            # weighted sum is zero because all previous rows were balanced.
            if any(x not in (-size, 0, size) for x in sums):
                return
            last = tuple(-x // size for x in sums)
            if last <= rows[-1]:
                return
            pattern = rows + (last,)
            if len(set(zip(*pattern))) == width:
                yield pattern, _rank(pattern)
            return

        for row in product((-1, 0, 1), repeat=width):
            if rows and row <= rows[-1]:
                continue
            if sum(x * v for x, v in zip(row, col_sizes)):
                continue
            updated = tuple(s + size * x for s, x in zip(sums, row))
            if any(abs(x) > remaining - size for x in updated):
                continue
            prefix = rows + (row,)
            if len(prefix) <= radius or _rank(prefix) <= radius:
                yield from build(prefix, updated, remaining - size)

    # At least two types on each side are needed for a nonzero change.
    # The forced last row is in the span of the preceding ones.
    yield from build((), (0,) * width, sum(row_sizes))


def _placements(sizes, k, *, ordered, eligible=None):
    """Place the small types as disjoint sets, leaving all other indices free."""
    small = [t for t, size in enumerate(sizes) if size < k]

    def place(depth, free, assigned, previous_first):
        if depth == len(small):
            yield assigned, free
            return
        label = small[depth]
        available = tuple(i for i in free if i > previous_first
                          and (eligible is None or i in eligible[label]))
        for group in combinations(available, sizes[label]):
            # With no large type left to fill a gap, the earliest free index
            # must go to this label. Combinations have increasing first index.
            if ordered and len(small) == len(sizes) and group[0] != free[0]:
                break
            used = set(group)
            rest = tuple(i for i in free if i not in used)
            extra = tuple((i, label) for i in group)
            yield from place(depth + 1, rest, assigned + extra, group[0] if ordered else -1)

    yield from place(0, tuple(range(sum(sizes))), (), -1)


def _assignments(free, types, sizes, opposite, pattern, allowed, *, ordered):
    """Count compatible large-type assignments with the given capacities."""
    target = tuple(sizes[t] for t in types)
    counts = {(0,) * len(types): 1}
    for i in free:
        choices = [
            t for t, label in enumerate(types)
            if all(pattern[label][other] in allowed[i][j] for j, other in opposite)
        ]
        next_counts = defaultdict(int)
        for used, count in counts.items():
            for t in choices:
                if used[t] == target[t]:
                    continue
                if ordered and t and not used[t - 1]:
                    # Within the large column types the first uses must occur
                    # in label order, just as for the small column types.
                    continue
                updated = used[:t] + (used[t] + 1,) + used[t + 1:]
                next_counts[updated] += count
        if not next_counts:
            return 0
        counts = next_counts
    return counts.get(target, 0)


def _multiplicity(pattern, row_sizes, col_sizes, k, allowed, allowed_t):
    """Sum over small placements. The two remaining assignments decouple."""
    large_rows = [a for a, size in enumerate(row_sizes) if size >= k]
    large_cols = [b for b, size in enumerate(col_sizes) if size >= k]
    if any(pattern[a][b] for a in large_rows for b in large_cols):
        return 0  # This would force a constant k-by-k square in the center.

    total = 0
    transposed = tuple(zip(*pattern))
    for small_rows, free_rows in _placements(row_sizes, k, ordered=False):
        # Check the small-small rectangle while choosing the column sets.
        eligible = {
            b: {j for j in range(len(allowed_t))
                if all(pattern[a][b] in allowed[i][j] for i, a in small_rows)}
            for b, size in enumerate(col_sizes) if size < k
        }
        for small_cols, free_cols in _placements(col_sizes, k, ordered=True, eligible=eligible):
            if any(0 not in allowed[i][j] for i in free_rows for j in free_cols):
                continue
            left = _assignments(free_rows, large_rows, row_sizes, small_cols,
                                pattern, allowed, ordered=False)
            if left:
                right = _assignments(free_cols, large_cols, col_sizes, small_rows,
                                     transposed, allowed_t, ordered=True)
                total += left * right
    return total


class RankBall:
    """Tables with the center's margins and real difference rank at most radius.

    The optional fixed map prescribes output bits at zero-based (row, column)
    positions. Tables are ordered lexicographically by their row-major bits.
    """

    def __init__(self, center: Iterable[Iterable[int]], radius: int, fixed: Mask | None = None):
        if type(radius) is not int or radius < 0:
            raise ValueError("radius must be a nonnegative integer")
        self._x = _table(center)
        self._m, self._n = len(self._x), len(self._x[0])
        # A zero-sum difference annihilates the constants on both sides.
        self._radius = min(radius, self._m - 1, self._n - 1)
        self._fixed = {}
        if fixed is not None:
            for (i, j), bit in fixed.items():
                if (type(i) is not int or type(j) is not int
                        or not (0 <= i < self._m and 0 <= j < self._n)):
                    raise ValueError("fixed position outside the table")
                self._fixed[i, j] = _bit(bit)
        self._singleton = (
            self._radius == 0
            or all(len(set(row)) == 1 for row in self._x)
            or all(len(set(col)) == 1 for col in zip(*self._x))
        )
        self._k = 1 if self._singleton else _threshold(self._x)

    def _counts(self, fixed: Mask) -> tuple[int, ...]:
        unchanged = all(self._x[i][j] == v for (i, j), v in fixed.items())
        counts = [int(unchanged)] + [0] * self._radius
        if self._singleton:
            return tuple(counts)

        # Each cell lists exactly the allowed values of the difference.
        allowed = tuple(
            tuple((fixed[i, j] - x,) if (i, j) in fixed else (-x, 1 - x)
                  for j, x in enumerate(row))
            for i, row in enumerate(self._x)
        )
        allowed_t = tuple(zip(*allowed))
        limit = 3 ** self._radius
        for b in range(2, min(limit, self._n) + 1):
            for col_sizes in _sizes(self._n, b):
                # Give all small column types the first labels.
                if any(u >= self._k > v for u, v in zip(col_sizes, col_sizes[1:])):
                    continue
                for a in range(2, min(limit, self._m) + 1):
                    for row_sizes in _sizes(self._m, a):
                        for pattern, t in _patterns(row_sizes, col_sizes, self._radius):
                            counts[t] += _multiplicity(
                                pattern, row_sizes, col_sizes, self._k, allowed, allowed_t,
                            )
        return tuple(counts)

    def counts(self) -> tuple[int, ...]:
        """Count by exact rank from 0 through min(radius, rows - 1, columns - 1)."""
        return self._counts(self._fixed)

    def count(self) -> int:
        """Number of tables satisfying the radius, margins and fixed bits."""
        return sum(self.counts())

    def _free_cells(self):
        for i in range(self._m):
            for j in range(self._n):
                if (i, j) not in self._fixed:
                    yield i, j

    def rank(self, table: Iterable[Iterable[int]]) -> int:
        """Zero-based lexicographic index of table. Raise ValueError for a nonmember."""
        y = _table(table)
        if len(y) != self._m or len(y[0]) != self._n:
            raise ValueError("incorrect table dimensions")
        if any(y[i][j] != v for (i, j), v in self._fixed.items()):
            raise ValueError("table violates a fixed bit")
        diff = tuple(tuple(b - a for a, b in zip(u, v)) for u, v in zip(self._x, y))
        if any(map(sum, diff)) or any(map(sum, zip(*diff))):
            raise ValueError("incorrect row or column sums")
        if _rank(diff) > self._radius:
            raise ValueError("table is outside the rank ball")

        if self._singleton:
            return 0
        index = 0
        prefix = self._fixed.copy()
        for i, j in self._free_cells():
            if y[i][j]:
                prefix[i, j] = 0
                index += sum(self._counts(prefix))
            prefix[i, j] = y[i][j]
        return index

    def unrank(self, index: int) -> Table:
        """Return the table at index. Raise IndexError if the index is out of range."""
        if type(index) is not int or index < 0 or index >= self.count():
            raise IndexError("rank-ball index out of range")
        if self._singleton:
            return self._x
        prefix = self._fixed.copy()
        for cell in self._free_cells():
            prefix[cell] = 0
            left = sum(self._counts(prefix))
            if index >= left:
                index -= left
                prefix[cell] = 1
        return tuple(tuple(prefix[i, j] for j in range(self._n)) for i in range(self._m))
