"""Exact small examples of the two catalogue questions in Section 10.

The encoder uses only integer and rational arithmetic. The decoder needs only
a list of coordinate positions, signed coordinate choices and finite words.
Python 3.10+ and the standard library suffice. Use small examples.
"""

from argparse import ArgumentParser
from collections import deque
from dataclasses import asdict, dataclass
from fractions import Fraction
from itertools import product
import json


def rows_and_pivots(rows):
    """Reduced nonzero rows over Q and their leading positions."""
    a = [list(map(Fraction, row)) for row in rows]
    leading = []
    for j in range(len(a[0]) if a else 0):
        r = len(leading)
        pivot = next((i for i in range(r, len(a)) if a[i][j]), None)
        if pivot is None:
            continue
        a[pivot], a[r] = a[r], a[pivot]
        a[r] = [x / a[r][j] for x in a[r]]
        for i, row in enumerate(a):
            if i != r and row[j]:
                a[i] = [x - row[j]*y for x, y in zip(row, a[r], strict=True)]
        leading.append(j)
        if len(leading) == len(a):
            break
    return a[:len(leading)], tuple(leading)


def coordinates(rows, vector):
    """Coefficients of a vector in independent rows, or None outside their span."""
    n = len(rows)
    extended = [(*row, *(j == i for j in range(n))) for i, row in enumerate(rows)]
    reduced, leading = rows_and_pivots(extended)
    if any(j >= len(vector) for j in leading):
        raise ValueError("basis must be independent")
    v = [*vector, *([0] * n)]
    for j, row in zip(leading, reduced, strict=True):
        v = [a - v[j]*b for a, b in zip(v, row, strict=True)]
    return None if any(v[:len(vector)]) else tuple(-a for a in v[len(vector):])


def difference(row, origin):
    return tuple(x-y for x, y in zip(row, origin, strict=True))


def direction(points):
    return rows_and_pivots(difference(v, points[0]) for v in points[1:])


def cube(words):
    points = sorted(set(map(tuple, words)))
    if not points or not points[0] or any(len(v) != len(points[0]) for v in points):
        raise ValueError("supply one or more nonempty words of equal length")
    if any(x not in (0, 1) or not isinstance(x, int) for v in points for x in v):
        raise ValueError("words must contain integer bits")
    return points


def signed_columns(columns, d):
    """Greedily enlarge the pair of minors of the affine-map lemma."""
    left, right, chosen = [], [], []

    def residual(j, indices):
        parts = [tuple(columns[k][i] for i in indices) for k in chosen]
        coeff = coordinates(parts, tuple(columns[j][i] for i in indices))
        return [columns[j][i] - sum(c * columns[k][i] for c, k in zip(coeff, chosen))
                for i in range(d)]

    while True:
        signs = [0] * len(columns)
        available = sorted(set(range(d)).difference(left, right))
        for j in range(len(columns)):
            if j in chosen:
                continue
            u, v = residual(j, left), residual(j, right)
            a, b = ([i for i in available if w[i]] for w in (u, v))
            pair = next(((x, y) for x, y in product(a, b) if x != y), None)
            if pair is not None:
                left.append(pair[0])
                right.append(pair[1])
                chosen.append(j)
                break
            where, w = (a, u) if len(a) <= 1 else (b, v)
            if where and abs(w[where[0]]) == 1:
                signs[j] = int(w[where[0]]) * (where[0]+1)
        else:
            # If any coefficient on one input row was discarded, that entire
            # row is charged in the rank bound. Retaining its signed entries is safe.
            return tuple(signs)


def pack_rows(rows, copies=42):
    """Minimize |D| + copies*rank(rows outside D) by matroid union.

    Each group is independent. Start a shortest exchange path at an unused
    row. When no path increases the packing, the reachable rows are spanned
    by the reachable part of every group. Their complement is the desired D.
    """
    if copies < 1:
        raise ValueError("copies must be positive")
    groups = [[] for _ in range(copies)]
    indices = set(range(len(rows)))
    while True:
        unused = sorted(indices.difference(*groups))
        queue = deque(unused)
        parent = {i: None for i in unused}
        found = None
        while queue and found is None:
            i = queue.popleft()
            for g, group in enumerate(groups):
                if i in group:
                    continue
                coeff = coordinates([rows[j] for j in group], rows[i])
                if coeff is None:
                    found = (i, g)
                    break
                for j, c in zip(group, coeff, strict=True):
                    if c and j not in parent:
                        parent[j] = (i, g)
                        queue.append(j)
        if found is None:
            removed = tuple(sorted(indices.difference(parent)))
            e = len(rows_and_pivots(rows[i] for i in parent)[1])
            if sum(map(len, groups)) != len(removed) + copies*e:
                raise ArithmeticError("packing failed to meet its rank bound")
            return removed, e
        i, g = found
        while True:
            groups[g].append(i)
            if parent[i] is None:
                break
            old = i
            i, g = parent[old]
            groups[g].remove(old)


def residual_word(word, inputs, signs, stored):
    x = [word[i] for i in inputs]
    other = (y for i, y in enumerate(word) if i not in inputs)
    tail = [y - (x[abs(code)-1] if code > 0 else -x[-code-1] if code < 0 else 0)
            for y, code in zip(other, signs, strict=True)]
    return tuple(x[i] for i in stored) + tuple(tail)


@dataclass(frozen=True)
class Host:
    """Finite description of an affine host over Q. Tuple indices start at zero."""
    inputs: tuple[int, ...]
    signs: tuple[int, ...]
    stored: tuple[int, ...]
    basis_words: tuple[tuple[int, ...], ...]

    @property
    def dimension(self):
        return len(self.inputs) - len(self.stored) + len(self.basis_words) - 1

    def contains(self, word):
        if len(word) != len(self.inputs) + len(self.signs):
            return False
        target = residual_word(word, self.inputs, self.signs, self.stored)
        origin, *others = self.basis_words
        return coordinates([difference(v, origin) for v in others],
                           difference(target, origin)) is not None


def encode(words):
    """Construct the first upper bound for any given nonempty cube subset."""
    points = cube(words)
    linear, inputs = direction(points)
    d = len(inputs)
    columns = [tuple(row[j] for row in linear)
               for j in range(len(points[0])) if j not in inputs]
    signs = signed_columns(columns, d)
    residual = [
        [column[i] - (code == i+1) + (code == -i-1)
         for column, code in zip(columns, signs, strict=True)]
        for i in range(d)
    ]
    stored, excess = pack_rows(residual)
    reduced = [residual_word(v, inputs, signs, stored) for v in points]
    basis = [reduced[0]]
    diffs = []
    for word in reduced[1:]:
        delta = difference(word, basis[0])
        if coordinates(diffs, delta) is None:
            basis.append(word)
            diffs.append(delta)
    host = Host(inputs, signs, stored, tuple(basis))
    if host.dimension != d + excess or len(points) * 2**excess > 2**d:
        raise ArithmeticError("the dimension or deficiency bound failed")
    return host


def common_name(first, second):
    """Return (2**least_common_slack, dimension) for two given cube sets.

    Rates use the actual input cardinalities. For flats, give every cube point.
    """
    a, b = sorted((cube(first), cube(second)), key=len, reverse=True)
    if len(a[0]) != len(b[0]):
        raise ValueError("the two sets must use the same ambient space")
    u, _ = direction(a)
    v, _ = direction(b)
    overlap = len(u) + len(v) - len(rows_and_pivots(u+v)[1])
    return min((
        max(Fraction(1), Fraction(len(a), 2**m),
            Fraction(len(b)*2**(3*m), 2**(4*min(m, overlap)))),
        m,
    ) for m in range(len(u)+1))


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("words", nargs="+", help="binary words in the same cube")
    parser.add_argument("--second", nargs="+", help="compare with a second set instead")
    args = parser.parse_args()
    try:
        first = [tuple(map(int, w)) for w in args.words]
        if args.second:
            second = [tuple(map(int, w)) for w in args.second]
            power, dim = common_name(first, second)
            print(f"2^minimum_slack = {power}, dimension = {dim}")
        else:
            host = encode(first)
            print(json.dumps(asdict(host)))
            print("affine dimension", len(host.inputs), "host dimension", host.dimension)
    except ValueError as error:
        parser.error(str(error))
