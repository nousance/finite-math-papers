"""Reconstruct the six fair-sign coefficients of Theorem 1 with exact integers.

The values of the finite sum alone are not certified finite-size probabilities.
Run with Python 3.10+ using only the standard library.
"""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import comb, factorial, prod


BOUNDARY = Fraction(1, 8)


def sign_words(size):
    return product((-1, 1), repeat=size)


def rank(rows):
    """Exact elimination on short integer rows."""
    basis = {}
    for row in rows:
        v = list(row)
        for i in range(len(v)):
            x = v[i]
            if not x:
                continue
            if i not in basis:
                basis[i] = v
                break
            w = basis[i]
            v = [w[i] * a - x * b for a, b in zip(v, w)]
    return len(basis)


def partitions(parts):
    """Unordered blocks of a prescribed size multiset, on a fixed label set."""
    return factorial(sum(parts)) // (
        prod(map(factorial, parts)) * prod(map(factorial, Counter(parts).values()))
    )


def ways(size, total):
    if abs(total) > size or (total + size) % 2:
        return 0
    return comb(size, (size + total) // 2)


def mass(parts):
    totals = (0,) if len(parts) == 2 else range(-min(parts), min(parts) + 1)
    return Fraction(sum(prod(ways(k, t) for k in parts) for t in totals), 2**sum(parts))


def classes():
    """Enumerate direction sizes. Two sums vanish, or three agree."""
    for length in (2, 3):
        for parts in combinations_with_replacement(range(1, 9), length):
            if length == 3 and sum(parts[-2:]) > 8:
                continue
            p = mass(parts)
            if p >= BOUNDARY:
                orientations = 2 ** (sum(parts) - (2 if length == 2 else 1))
                yield parts, p, partitions(parts) * orientations


def sign_span(parts):
    """Separate check of closure using the actual accepted points."""
    cuts = [sum(parts[:i]) for i in range(len(parts) + 1)]
    for row in sign_words(sum(parts)):
        sums = [sum(row[i:j]) for i, j in zip(cuts, cuts[1:])]
        accepted = not any(sums) if len(parts) == 2 else len(set(sums)) == 1
        if accepted:
            yield row


def six_without_copy():
    """Count sign sections directly, without the parity criterion of the proof."""
    directions = [(1, *tail) for tail in sign_words(3)]
    good = 0
    for columns in combinations(directions, 6):
        generators = list(zip(*columns))
        assert rank(generators) == 4
        inside = [v for v in sign_words(6) if rank([*generators, v]) == 4]
        if len(inside) == 8:
            good += 1
    return good * factorial(6) * 2**6 // (factorial(4) * 2**4)


def shadow(parts):
    """Identify nonzero quotient lines by recording differences from each block's first sign."""
    cuts = [sum(parts[:i]) for i in range(len(parts) + 1)]
    lines = set()
    for row in sign_words(sum(parts)):
        v = tuple(y - row[i] for i, j in zip(cuts, cuts[1:]) for y in row[i+1:j])
        if any(v):
            lines.add(min(v, tuple(-x for x in v)))
    return len(lines)


def coefficient_tables():
    """Each entry is a sparse polynomial in the basis binom(n,k), on both sides."""
    shared = defaultdict(Counter)
    for parts, p, count in classes():
        shared[p][sum(parts)] += 2 * count
    orientations = 5 * 2**4  # one line of magnitudes 2,1,1,1,1
    shared[BOUNDARY][6] += 2 * (comb(6, 2)*2*orientations + six_without_copy())
    shared[BOUNDARY][7] += 2 * comb(7, 5)*orientations*2
    tail = shared[BOUNDARY].copy()
    point = shared[BOUNDARY].copy()
    for parts in ((4,), (3, 2), (2, 2, 2)):
        count = 2 * partitions(parts) * 2**3
        r = shadow(parts)
        tail[sum(parts)] += count * (1-r)
        point[sum(parts)] -= count * r
    return {**shared, BOUNDARY: tail}, {**shared, BOUNDARY: point}


def evaluate(n, table):
    """Evaluate the signed finite sum exactly. It omits the asymptotic remainder."""
    if n < 2:
        raise ValueError("corank two requires n at least 2")
    return sum(sum(a * comb(n, k) for k, a in polynomial.items()) * p**n
               for p, polynomial in table.items())


def check():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    for parts, p, _ in classes():
        rows = list(sign_span(parts))
        assert Fraction(len(rows), 2**sum(parts)) == p
        assert rank(rows) == sum(parts)-2
    assert six_without_copy() == 1440
    assert [shadow(p) for p in ((4,), (3, 2), (2, 2, 2))] == [7, 10, 13]
    tail, point = coefficient_tables()
    common = {
        Fraction(1, 4): {4: 24, 3: 8},
        Fraction(3, 16): {6: 480, 5: 320},
        Fraction(5, 32): {8: 3584, 7: 2688, 6: 960},
        Fraction(9, 64): {8: 4480, 7: 8960},
        Fraction(35, 256): {10: 23040, 9: 18432},
    }
    assert tail == {**common, BOUNDARY: {8: 53760, 7: 6720, 6: 4800, 5: -1440, 4: -96}}
    assert point == {**common, BOUNDARY: {8: 53760, 7: 6720, 6: 4560, 5: -1600, 4: -112}}
    # Independent check. The difference must equal the leading term for corank three.
    stirling = [1]
    for n in range(1, 101):
        stirling = [0] + [stirling[k-1]+(k*stirling[k] if k<n else 0) for k in range(1, n+1)]
        if n >= 3:
            assert evaluate(n, tail)-evaluate(n, point) == 16*stirling[n-3]*BOUNDARY**n
    print("All six coefficient pairs agree. The next-tail identity holds for 3 <= n <= 100.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--n", type=int, help="evaluate the truncated sums")
    args = parser.parse_args()
    check()
    if args.n is not None:
        if args.n < 2:
            parser.error("--n must be at least 2")
        for event, table in zip(("tail", "exact"), coefficient_tables()):
            print(f"{event} finite sum at n={args.n} = {evaluate(args.n, table)}")
