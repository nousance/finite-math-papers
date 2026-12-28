"""Check the explicit ranges for orders in the paper on clique counts, section 11.5.

The letters are those of Appendix A. A plan is given by its blocks (ell, t, g).
Its first unit has a_0 = t_1 (2 g_1 + 3) - 1 single points, so h_1 = 0. The file
order_ranges.json lists plans, each with an interval of values z that it serves.
The program checks with exact integers

  1. that every pair (n, z) of integers with 515 <= n < 67960 and
     n/2 < z <= r(n) n has a certificate in the sense of Proposition A.10,
  2. that for the numbers n in the table of section 11.5 every z with
     n/2 < z < E_0 has one,
  3. that Q <= n/20 for s = 1 in Theorem 11.2 when n >= 67960.

It stops with an error if one of these checks fails.
"""

from fractions import Fraction
from json import loads
from math import prod
from pathlib import Path

RATES = [(515, Fraction(3, 4)), (736, Fraction(4, 5)), (1699, Fraction(9, 10)), (3900, Fraction(19, 20))]
TOP = 67960


class Plan:
    """A plan with at least one block, in the letters of sections A.4 and A.7."""

    def __init__(self, a0, blocks):
        self.blocks = [tuple(block) for block in blocks]
        K = len(self.blocks)
        assert a0 >= 0 and K >= 1
        self.a, self.h, self.m = {1: a0}, {}, {0: a0}  # indexed as in the paper
        self.X = a0
        for k, (ell, t, g) in enumerate(self.blocks, 1):
            assert ell >= 1 and t >= 1 and g >= 0 and 2**g >= ell
            q = 2**ell
            self.a[k + 1] = self.a[k] + t * q
            self.h[k] = self.a[k] - t * (2 * g + 3) + 1
            self.m[k] = self.a[k + 1] + q + t * (2 * g + 2)
            self.X += ell + 1 + 2 * g + 2 * t
        self.b = self.a[K + 1]
        # The plan is a plan on [m] for m = top. It must be admissible:
        self.top = max(self.m.values())
        assert all(self.h[k] >= 0 for k in range(1, K + 1))
        assert all(self.m[k] <= self.h[k + 2] for k in range(K - 1))
        assert self.m[K - 1] <= self.b
        # The bound U for the number of antichains that meet the further points:
        self.U = 2 ** (a0 + 1)
        for k, (ell, t, g) in enumerate(self.blocks, 1):
            weights = [3 * t, 2 * t] + [t * 2**i for i in range(1, ell)] + [2 * t] * (2 * g)
            choices = prod(1 + 2**w for w in weights)
            self.U += (2 * t + 1) * choices << (self.h[k] + 2**ell + 2 * t - 1)

    def certificate(self, n, z):
        """The conditions for a certificate in section A.7."""
        return (
            self.top <= z - 2
            and self.U <= 1 << (z - 2)
            and 2 * z + self.X - self.b + 3 <= n <= z - 2 + self.X + (1 << (z - 1 - self.b))
        )


def fitted(blocks):
    """The plan with these blocks and h_1 = 0."""
    _, t, g = blocks[0]
    return Plan(t * (2 * g + 3) - 1, blocks)


def serve(plans):
    """Return the plan for each z. The intervals of the list must follow one another."""
    found = {}
    for first, last, blocks in plans:
        assert first <= last and (not found or first == max(found) + 1)
        plan = fitted(blocks)
        found.update(dict.fromkeys(range(first, last + 1), plan))
    return found


def largest(n):
    """The largest integer z with z <= r(n) n."""
    return int([rate for start, rate in RATES if start <= n][-1] * n)


def check_ranges(plans):
    """Check 1. For fixed z the numbers n that need a certificate form an interval."""
    served = serve(plans)
    limits = {n: largest(n) for n in range(515, TOP)}
    assert all(limits[n] <= limits[n + 1] for n in range(515, TOP - 1))
    n = 515
    pairs = 0
    for z in range(515 // 2 + 1, limits[TOP - 1] + 1):
        while limits[n] < z:
            n += 1
        # Now n is the least number with z <= r(n) n, and n/2 < z bounds it from above.
        greatest = min(2 * z - 1, TOP - 1)
        assert n <= greatest
        # The conditions depend on n only through an interval, so two values are enough.
        assert served[z].certificate(n, z) and served[z].certificate(greatest, z)
        pairs += greatest - n + 1
    assert pairs == sum(limits[n] - n // 2 for n in limits)
    assert set(served) == set(range(515 // 2 + 1, limits[TOP - 1] + 1))
    print(f"{len(plans)} plans, z from {min(served)} to {max(served)}: all {pairs} pairs (n, z) have a certificate")


def check_table(table):
    """Check 2."""
    print("n, E_0, n - E_0, number of plans")
    for n, entry in table.items():
        n, bound, served = int(n), entry["E0"], serve(entry["plans"])
        assert all(served[z].certificate(n, z) for z in range(n // 2 + 1, bound))
        print(n, bound, n - bound, len(entry["plans"]))


def constant(s, g, N):
    """The number Q of Theorem 11.2."""
    e = 2 * g + 10 * 2**s - 9
    return N * (N + s + 2 * e) // (2 * s) + 2 * (N + e) + (2 * s + 1) * (2 * s + 3 * g + 18) + 412 * g + 647


def check_large():
    """Check 3 for the numbers N = ceil(log_2 n) up to 1000. The paper proves it for all N."""
    for N in range(17, 1001):
        g = (N - 1).bit_length()
        least = max(TOP, 2 ** (N - 1) + 1)
        Q = constant(1, g, N)
        assert N <= 2**g and 20 * Q <= least
        assert Q <= 3 * N**2 + 452 * N + 800
        assert N < 19 or 20 * (3 * N**2 + 452 * N + 800) <= 2 ** (N - 1)
        if N < 20:
            print(f"N = {N}, g = {g}: Q = {Q}, and 20 Q = {20 * Q} <= {least} <= n")


if __name__ == "__main__":
    data = loads(Path(__file__).with_suffix(".json").read_text())
    check_ranges(data["plans"])
    check_table(data["table"])
    check_large()
    print("all checks passed")
