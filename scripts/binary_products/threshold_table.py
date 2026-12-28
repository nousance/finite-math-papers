"""Recover a threshold graph and check every entry at a maximal size pair.

Input: a zero-one table as in Theorem S, one row per line. Whitespace
separates entries. A missing zero border is an error. The output uses bit
masks for subsets of graph vertices. Row and column flips are bits.
With --basis, return row and column indices and an integer factorization.
"""

from __future__ import annotations

import argparse
import json
import sys
from typing import NamedTuple

from frontier import optimum


class Model(NamedTuple):
    word: str
    cliques: tuple[int, ...]
    stable: tuple[int, ...]
    row_flips: tuple[int, ...]
    column_flips: tuple[int, ...]

    def transpose(self):
        return Model(self.word.translate(str.maketrans("UI", "IU")), self.stable,
                     self.cliques, self.column_flips, self.row_flips)


def _candidate(rows):
    """Two columns differing up to sign in just one row give a possible apex."""
    m = len(rows)
    full = (1 << m) - 1
    seen = set()
    for column in zip(*rows):
        value = sum(bit << i for i, bit in enumerate(column))
        for i in range(m):
            if (value ^ (1 << i)) in seen:
                return i
        seen.update((value, value ^ full))
    return None


def _remove(rows, apex):
    """Group columns after making one retained row positive, then undo the signs."""
    keep = rows[:apex] + rows[apex + 1:]
    lookup = {}
    groups = []
    for column in zip(*keep):
        key = tuple(x ^ column[0] for x in column)
        groups.append(lookup.setdefault(key, len(lookup)))
    if 2 * len(lookup) != len(rows[0]):
        raise ValueError("deletion failed to pair all columns")
    smaller = _recover(tuple(zip(*lookup)))
    bit = 1 << len(smaller.word)
    flips = tuple(x ^ smaller.column_flips[j] for x, j in zip(keep[0], groups))
    stable = tuple(smaller.stable[j] | ((x ^ f) * bit)
                   for x, j, f in zip(rows[apex], groups, flips))
    cliques = smaller.cliques[:apex] + (bit,) + smaller.cliques[apex:]
    signs = smaller.row_flips[:apex] + (0,) + smaller.row_flips[apex:]
    return Model(smaller.word + "I", cliques, stable, signs, flips)


def _recover(rows):
    if len(rows) == len(rows[0]) == 1:
        return Model("", (0,), (0,), (rows[0][0],), (0,))
    apex = _candidate(rows)
    if apex is not None:
        return _remove(rows, apex)
    other = tuple(zip(*rows))
    apex = _candidate(other)
    if apex is None:
        raise ValueError("no pair of types differs at just one entry up to sign")
    return _remove(other, apex).transpose()


def verify(rows, result):
    """Check the word, the size bound, the two subset families and all entries."""
    word, C, D, flips, signs = result
    if set(word) - set("IU"):
        raise ValueError("unknown graph operation")
    if len(rows) != len(C) or len(flips) != len(C) or len(signs) != len(D):
        raise ValueError("incorrect dimensions")
    if any(x not in (0, 1) for x in flips + signs):
        raise ValueError("bad sign")
    a = b = 1
    for letter in word:
        a, b = (2 * a, b + 1) if letter == "U" else (a + 1, 2 * b)
    if (a, b) != (len(C), len(D)):
        raise ValueError("incorrect family sizes")
    quota = optimum(len(word), a)
    if quota is None or (a, b) != (quota.a, quota.b):
        raise ValueError("size pair is not maximal")
    for family, kind in ((C, "U"), (D, "I")):
        if len(set(family)) != len(family):
            raise ValueError("repeated label")
        for mask in family:
            if mask < 0 or mask >= 1 << len(word):
                raise ValueError("label outside vertex set")
            # Every vertex of the subset except the earliest must have
            # joined all earlier vertices (clique) or none (stable set).
            later = mask & (mask - 1)
            while later:
                if word[later.bit_length() - 1] != kind:
                    raise ValueError("invalid clique or stable set")
                later ^= 1 << (later.bit_length() - 1)
    for row, x, f in zip(rows, C, flips):
        if len(row) != len(D) or any(z != (f ^ g ^ (x & y).bit_count())
                                     for z, y, g in zip(row, D, signs)):
            raise ValueError("entries disagree with the model")


def _read(table, *, require_origins=True):
    rows = tuple(map(tuple, table))
    if not rows or not rows[0]:
        raise ValueError("empty input")
    if any(len(row) != len(rows[0]) or any(type(x) is not int or x not in (0, 1) for x in row)
           for row in rows):
        raise ValueError("malformed zero-one matrix")
    if require_origins and (not any(not any(row) for row in rows)
                            or not any(not any(col) for col in zip(*rows))):
        raise ValueError("the matrix must include the zero row and column")
    return rows


def recover(table):
    rows = _read(table)
    result = _recover(rows)
    verify(rows, result)
    return result


class Basis(NamedTuple):
    rows: tuple[int, ...]
    columns: tuple[int, ...]
    coefficients: tuple[tuple[int, ...], ...]


def _cut(rows, cols):
    """Take the first balanced column whose deletion leaves all others distinct."""
    if len(rows) % 2:
        return None
    for j, col in enumerate(cols):
        if sum(col) * 2 != len(rows):
            continue
        keep = tuple(i for i, x in enumerate(col) if not x)
        rest = tuple(k for k in range(len(cols)) if k != j)
        if len({tuple(cols[k][i] for i in keep) for k in rest}) != len(rest):
            continue
        reduced = tuple(rows[i][:j] + rows[i][j + 1:] for i in keep)
        r, c = _triangle(reduced)
        return (col.index(1), *(keep[i] for i in r)), (j, *(rest[k] for k in c))
    return None


def _triangle(rows):
    if rows == ((0,),):
        return (), ()
    cols = tuple(zip(*rows))
    cut = _cut(rows, cols)
    if cut is not None:
        return cut
    cut = _cut(cols, rows)
    if cut is None:
        raise ValueError("no balanced cut in either orientation")
    r, c = cut
    return c[::-1], r[::-1]


def verify_basis(table, result):
    """Verify both bounds on the rank using only integral arithmetic.

    This check works independently of the size test and of the graph model.
    A unit triangular submatrix witnesses the lower bound. Equality of the
    full table and the indicated product witnesses the upper bound.
    """
    rows = _read(table, require_origins=False)
    r, c, coeff = result
    m = len(r)
    for indices, bound in ((r, len(rows)), (c, len(rows[0]))):
        if len(indices) != m or any(type(i) is not int or not 0 <= i < bound for i in indices):
            raise ValueError("bad index or basis length")
        if len(set(indices)) != m:
            raise ValueError("repeated index")
    if len(coeff) != m or any(len(row) != len(rows[0]) or
                              any(type(x) is not int for x in row) for row in coeff):
        raise ValueError("expected an integer coefficient matrix")
    for i in range(m):
        if rows[r[i]][c[i]] != 1 or any(rows[r[i]][c[j]] for j in range(i)):
            raise ValueError("the indicated minor is not unit upper triangular")
    for row in rows:
        active = [k for k in range(m) if row[c[k]]]
        if any(sum(coeff[k][j] for k in active) != y for j, y in enumerate(row)):
            raise ValueError("the product differs from the input")
    return m


def basis(table):
    """Return a rank witness for a maximal table without recovering its graph."""
    rows = _read(table)
    r, c = _triangle(rows)
    coeff = [None] * len(r)
    for i in reversed(range(len(r))):
        row = rows[r[i]]
        above = [k for k in range(i + 1, len(r)) if row[c[k]]]
        coeff[i] = tuple(y - sum(coeff[k][j] for k in above) for j, y in enumerate(row))
    result = Basis(r, c, tuple(coeff))
    m = verify_basis(rows, result)
    quota = optimum(m, len(rows))
    if quota is None or (len(rows), len(rows[0])) != (quota.a, quota.b):
        raise ValueError("size pair is not maximal")
    if len(set(rows)) != len(rows) or len(set(zip(*rows))) != len(rows[0]):
        raise ValueError("repeated type")
    return result


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--basis", action="store_true", help="find an integral basis instead")
    args = parser.parse_args()
    try:
        process = basis if args.basis else recover
        result = process(map(int, line.split()) for line in sys.stdin if line.strip())
    except ValueError as exc:
        parser.error(str(exc))
    print(json.dumps(result._asdict()))
