"""A finite two-point lower bound for the anonymous three-slot example."""

from fractions import Fraction
from itertools import permutations
from math import ceil, comb, prod


def dice(side, rho=Fraction(1, 2)):
    """Move the first pair from Table 2 towards the uniform type."""
    if not 0 < rho <= 1:
        raise ValueError("need 0 < rho <= 1")
    base = {
        "A": [(3, (1, 17, 18)), (11, (3, 11, 22))],
        "B": [(11, (2, 13, 21)), (3, (6, 7, 23))],
    }
    return [(Fraction(weight, 14), tuple(Fraction(1, 3) + Fraction(rho) * Fraction(x - 12, 36)
                                        for x in vector)) for weight, vector in base[side]]


def law(mixture, n):
    """One report. Enumerate only the nondecreasing triples, using orbit sizes."""
    if not isinstance(n, int) or n < 1:
        raise ValueError("group size must be a positive integer")
    result = {}
    for a in range(n // 3 + 1):
        for b in range(a, (n - a) // 2 + 1):
            triple = (a, b, n - a - b)
            mass = sum(
                weight * prod(x ** j for x, j in zip(p, order))
                for order in set(permutations(triple))
                for weight, p in mixture
            )
            result[triple] = comb(n, a) * comb(n - a, b) * mass
    return result


def distance(first, second):
    """W1 on two atoms against two atoms with the orbit maximum norm."""
    w, v = first[0][0], second[0][0]
    costs = [max(abs(a - b) for a, b in zip(sorted(p), sorted(q)))
             for _, p in first for _, q in second]
    return min(
        sum(c * t for c, t in zip(costs, (x, w - x, v - x, 1 - w - v + x)))
        for x in (max(0, w + v - 1), min(w, v))
    )


def contributions(first, second):
    """Rational cellwise upper bounds on squared Hellinger distance."""
    return [
        (first[u] - second[u]) ** 2 / (first[u] + second[u])
        for u in sorted(first) if first[u] + second[u]
    ]


def obstruction(n=9, rho=Fraction(1, 2)):
    """Return a group count and a guaranteed lower bound on worst-case mean error.

    A count of None means the two laws coincide for every number of groups.
    Zero means this sufficient bound gives no positive group count.
    """
    first, second = dice("A", rho), dice("B", rho)
    error = sum(contributions(law(first, n), law(second, n)))
    return (None if not error else 1 // (4 * error)), distance(first, second) / 4


if __name__ == "__main__":
    a, b = law(dice("A"), 9), law(dice("B"), 9)
    rounded = [ceil(10 ** 15 * term) for term in contributions(a, b)]
    print("Outcomes:", sorted(a))
    print("Upward-rounded terms in units of 10^-15:", rounded, "sum", sum(rounded))
    print("n  groups covered by the bound  worst-case expected error at least")
    for n in (8, 9, 10, 12, 16, 24):
        count, lower = obstruction(n)
        print(n, "all" if count is None else count, lower)
