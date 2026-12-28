"""Exact small cases for the definitions in Review/LostCycle, written from the definitions.

A type is a tuple of slot probabilities in their order around the cycle. A mixture is a list of
pairs (probability, type). All numbers are exact fractions.
"""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, product
from math import prod


def shifts(v):
    return [v[a:] + v[:a] for a in range(len(v))]


def results(m, n):
    """For each report of n trials: the counts of the results with this report, and how many have them."""
    found = {}
    for y in product(range(m), repeat=n):
        counts = tuple(y.count(i) for i in range(m))
        found.setdefault(min(shifts(counts)), Counter())[counts] += 1
    return found


def reports(mixture, table):
    """The probability of every report for a group from the mixture."""
    return [sum(w * k * prod(x**c for x, c in zip(p, counts)) for w, p in mixture for counts, k in same.items())
            for same in table.values()]


def types(m, d):
    """One vector from each class of vectors with entries k/d and sum 1, up to shifts."""
    found = {min(shifts(v)) for v in product(range(d + 1), repeat=m) if sum(v) == d}
    return [tuple(F(k, d) for k in v) for v in sorted(found)]


def relations(rows):
    """A basis of the linear relations between the rows."""
    size = len(rows)
    rows, done = [list(r) + [F(i == j) for j in range(size)] for i, r in enumerate(rows)], 0
    for c in range(len(rows[0]) - size):
        at = next((i for i in range(done, size) if rows[i][c]), None)
        if at is None:
            continue
        rows[done], rows[at] = rows[at], rows[done]
        for i in range(done + 1, size):
            f = rows[i][c] / rows[done][c]
            rows[i] = [x - f * y for x, y in zip(rows[i], rows[done])]
        done += 1
        if done == size:
            break
    return [r[-size:] for r in rows[done:]]


def confused(some, h, n):
    """Do two different mixtures of at most h of these types have the same reports of n trials?

    The difference of two such mixtures is a relation between the reports of at most 2h types, with at
    most h positive and at most h negative terms. If there is one, then one with the fewest types is
    the only relation between its types, up to a factor. So it is enough to look at those.
    """
    table = results(len(some[0]), n)
    laws = [reports([(1, p)], table) for p in some]
    for size in range(2, 2 * h + 1):
        for chosen in combinations(laws, size):
            basis = relations(chosen)
            if len(basis) == 1 and all(basis[0]) and sum(x > 0 for x in basis[0]) <= h >= sum(x < 0 for x in basis[0]):
                return True
    return False


def first_difference(mu, nu):
    n = 0
    while True:
        table = results(len(mu[0][1]), n)
        a, b = reports(mu, table), reports(nu, table)
        assert sum(a) == sum(b) == 1
        if a != b:
            return n
        n += 1


def over(d, *v):
    assert sum(v) == d
    return tuple(F(k, d) for k in v)


def backwards(mixture):
    return [(w, p[::-1]) for w, p in mixture]


if __name__ == "__main__":
    for m, d, h in (2, 6, 1), (2, 6, 2), (3, 9, 1), (3, 9, 2), (4, 8, 1):
        some = types(m, d)
        least = next(n for n in range(20) if not confused(some, h, n))
        print(f"m={m} entries k/{d} types {len(some)} h={h} least size {least} mh={m * h}")

    p, q = over(6, 4, 1, 1), over(6, 0, 3, 3)
    for n in 2, 3:
        same = results(3, n)[min(shifts((n, 0, 0)))]
        print(f"m=3 h=1, all of {n} trials in one slot:", *(reports([(1, v)], {0: same})[0] for v in (p, q)))
    print("  first difference", first_difference([(1, p)], [(1, q)]))

    two = [(F(1, 2), over(9, 0, 4, 5)), (F(1, 2), over(9, 1, 6, 2))]
    print("m=3 h=2, against itself backwards: first difference", first_difference(two, backwards(two)))
    two = [(F(6, 17), over(22, 11, 7, 0, 4)), (F(11, 17), over(22, 9, 10, 2, 1))]
    print("m=4 h=2, against itself backwards: first difference", first_difference(two, backwards(two)))
    other = [(F(5, 32), over(1, 1, 0, 0)), (F(27, 32), over(9, 1, 4, 4))]
    print("m=3, one type against two: first difference", first_difference([(1, p)], other))
