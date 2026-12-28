"""Finite counts and explicit cutoffs for Paper 1.

Use 'counts m n k [--bits]' for a finite calculation. 'uniform e' uses only
e = floor(log_2 n), even if n cannot be represented. 'sparse n k' takes the
actual longer dimension. Use 'loss n k' for the written bound in Section 11.
No floating point enters the bounds.
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from fractions import Fraction
from math import comb, isqrt


def _partitions(n, r):
    """Entry i gives S(n+1, i+1). One class is distinguished by the extra label."""
    counts = [1] + [0] * r
    for t in range(1, n + 1):
        for i in range(min(t, r), 0, -1):
            counts[i] = counts[i - 1] + (i + 1) * counts[i]
    return counts


@dataclass(frozen=True)
class Bounds:
    """In counts on the independent interior (all entries for bits)."""

    total: int
    exact_lower: int
    exact_upper: int
    tail_lower: int
    tail_upper: int

    def probabilities(self):
        return {
            "exact": (Fraction(self.exact_lower, self.total),
                      Fraction(self.exact_upper, self.total)),
            "tail": (Fraction(self.tail_lower, self.total),
                     Fraction(self.tail_upper, self.total)),
        }


def counts(m: int, n: int, k: int, *, bits: bool = False) -> Bounds:
    """Enclose real rank m-k and rank at most m-k by two binary counts.

    Signs are reduced by a border. For bits of real rank j count all
    choices of j nonzero row types independent modulo two, or similarly
    j column types, with the intersection subtracted. For the upper bound
    use the entire rank-at-most-j event modulo two.
    """
    if not 1 <= m <= n or not 1 <= k <= m - int(not bits):
        raise ValueError("need 1 <= m <= n, 1 <= k < m (k = m also allowed for bits)")
    m -= int(not bits)
    n -= int(not bits)
    r = m - k
    total = 1 << (m * n)
    if r == 0:
        return Bounds(total, 1, 1, 1, 1)

    first = _partitions(m, r)
    second = _partitions(n, r)
    rank_lower = tail_lower = tail_upper = 1
    from_m = from_n = invertible = 1
    for j in range(1, r + 1):
        i = 1 << (j - 1)
        from_m *= (1 << m) - i
        from_n *= (1 << n) - i
        invertible *= i  # GL(j,2)/GL(j-1,2) = 2^(j-1) (2^j-1)
        invertible *= 2 * i - 1
        a, b = first[j], second[j]
        rank_lower = a * from_n + b * from_m - a * b * invertible
        tail_lower += rank_lower
        tail_upper += from_m * from_n // invertible
    if r <= 2:
        # At binary real rank two either the rows or the columns have
        # only two nonzero types. Both bases are independent modulo two.
        tail_upper = tail_lower
    return Bounds(total, rank_lower, tail_upper - tail_lower + rank_lower,
                  tail_lower, tail_upper)


def exponent_loss(n: int, k: int) -> Fraction:
    """Upper bound for Section 11, rounded outwards. Only bits allow k = m."""
    if n < 2 or not 1 <= k <= n:
        raise ValueError("need n >= 2 and 1 <= k <= n")
    root = 1 + isqrt(n - 1)
    return min(
        Fraction(1),
        Fraction(1540 * k + 1025 * root + 1, n),
        Fraction(6350, n.bit_length() - 1),
    )


def uniform_cutoffs(e: int) -> tuple[int | None, int | None]:
    """Largest u in Corollary 11.1 and in the all-k part of Theorem B.1."""
    if e < 0:
        raise ValueError("floor(log_2 n) must be nonnegative")
    old = (e.bit_length() - 1) // 211
    new = isqrt(e >> 61)
    return old if old >= 16 else None, new if new >= 16 else None


def linear_cutoff(e: int) -> int | None:
    """Largest w in the bound following Theorem B.4, with e = floor(log_2 n)."""
    if e < 0:
        raise ValueError("floor(log_2 n) must be nonnegative")
    w = e >> 61
    return w if w >= 16 else None


def sparse_cutoff(n: int, k: int) -> int | None:
    """Largest u allowed by the second alternative in Theorem B.1."""
    if not 1 <= k <= n:
        raise ValueError("need 1 <= k <= n")
    cap = min(n // (k << 56), isqrt(n >> 66))
    lo, hi = 15, cap + 1
    while lo + 1 < hi:
        u = (lo + hi) // 2
        if u * u * (u - 1).bit_length() <= n >> 66:
            lo = u
        else:
            hi = u
    return lo if lo >= 16 else None


def _show(name, u, parameter="u"):
    if u is None:
        print(name, "outside stated range")
    else:
        print(name, f"{parameter} = {u}, relative exponent loss <= {Fraction(7, u)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    modes = parser.add_subparsers(dest="mode", required=True)
    finite = modes.add_parser("counts")
    for arg in ("m", "n", "k"):
        finite.add_argument(arg, type=int)
    finite.add_argument("--bits", action="store_true")
    modes.add_parser("uniform").add_argument("e", type=int)
    loss = modes.add_parser("loss", help="paper bound on the relative exponent loss")
    loss.add_argument("n", type=int)
    loss.add_argument("k", type=int)
    small = modes.add_parser("sparse")
    small.add_argument("n", type=int)
    small.add_argument("k", type=int)
    args = parser.parse_args()
    try:
        if args.mode == "counts":
            bounds = counts(args.m, args.n, args.k, bits=args.bits)
            for event, (lower, upper) in bounds.probabilities().items():
                print(event, lower, "to", upper)
        elif args.mode == "loss":
            print("Section 11, relative exponent loss <=", exponent_loss(args.n, args.k))
        elif args.mode == "uniform":
            old, new = uniform_cutoffs(args.e)
            _show("Corollary 11.1", old)
            _show("Theorem B.1", new)
            _show("Bound after Theorem B.4", linear_cutoff(args.e), "w")
        else:
            _show("Theorem B.1 (second alternative)", sparse_cutoff(args.n, args.k))
    except ValueError as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
