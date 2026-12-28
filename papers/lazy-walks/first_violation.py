#!/usr/bin/env python3
"""The first even length at which equal steps break the bound at p = 1/22.

For n independent fair signs let M be the probability that the sum is zero. For n independent
steps that are 1 and -1 with probability p each and otherwise 0, let Z be that probability. The
paper asks for which n the inequality 2 (1-4p+6p^2) M <= Z fails. All arithmetic is exact.

    python3 first_violation.py [DENOMINATOR]        p = 1/DENOMINATOR, 22 if not given
"""
import sys
from math import comb


def lazy(n, d):
    """d^n times the probability that n lazy steps with p = 1/d return to zero."""
    return sum(comb(n, 2*j) * comb(2*j, j) * (d-2)**(n-2*j) for j in range(n//2 + 1))


def fails(n, d):
    # 2 (d^2-4d+6)/d^2 * binom(n,n/2)/2^n > lazy/d^n
    return 2 * (d*d - 4*d + 6) * comb(n, n//2) * d**n > lazy(n, d) * d*d * 2**n


d = int(sys.argv[1]) if len(sys.argv) > 1 else 22
# The limit of the ratio exceeds one exactly when 32 p (1-4p+6p^2)^2 > 1.
if 32 * (d*d - 4*d + 6)**2 <= d**5:
    sys.exit(f"p = 1/{d} lies below the crossing. The limit of the ratio is at most one.")
n = next(n for n in range(2, 10**5, 2) if fails(n, d))
print(f"p = 1/{d}: no failure at even lengths below {n}, failure at {n}")
