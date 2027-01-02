"""Signed pairs, balanced fours and extra sign vectors, with finite lower bounds.

The rates in the paper are asymptotic. The lower bounds here hold at each
size by two-term inclusion-exclusion, without a bound on the unknown error.
The three nonnegative integer weights are in the order -1, 0, +1.
"""

from argparse import ArgumentParser
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from functools import cache
from itertools import product
from math import comb, prod


@dataclass(frozen=True)
class Law:
    """Integer weights of an i.i.d. entry. A common factor is harmless."""

    minus: int = 1
    zero: int = 0
    plus: int = 1

    def __post_init__(self):
        weights = (self.minus, self.zero, self.plus)
        if any(type(w) is not int or w < 0 for w in weights) or not sum(weights):
            raise ValueError("need three nonnegative integer weights of positive sum")

    @property
    def total(self):
        return self.minus + self.zero + self.plus

    def words(self, k):
        alphabet = tuple(
            (x, w) for x, w in [(-1, self.minus), (0, self.zero), (1, self.plus)] if w
        )
        for pairs in product(alphabet, repeat=k):
            yield tuple(x for x, w in pairs), prod(w for x, w in pairs)


def signs(k):
    """One representative for each coefficient vector up to reversal of sign."""
    for tail in product((-1, 1), repeat=k-1):
        yield (1, *tail)


def value(s, x):
    return sum(a*b for a, b in zip(s, x, strict=True))


def hit(s, x):
    # A triple proposes a sign. A pair or four imposes a zero sum.
    return abs(value(s, x)) == (1 if len(s) == 3 else 0)


@cache
def mass(s, law):
    return Fraction(
        sum(w for x, w in law.words(len(s)) if hit(s, x)),
        law.total**len(s),
    )


def expectation(n, r, k, law):
    """Expected number on r row labels and n columns, one orientation."""
    return comb(r, k) * sum(mass(s, law)**n for s in signs(k))


@cache
def shared_mass(s, t, h, law):
    """Mass for two supports with h sites in common in one coordinate."""
    if h == 0:
        return mass(s, law) * mass(t, law)
    k, l = len(s), len(t)
    weight = sum(
        w for x, w in law.words(k+l-h)
        if hit(s, x[:k]) and hit(t, x[:h] + x[k:])
    )
    return Fraction(weight, law.total**(k+l-h))


def same_side(n, r, k, l, law):
    """Sum over distinct witnesses on r row labels. Unordered for k=l."""
    if max(k, l) > r:
        return Fraction(0)
    result = Fraction(0)
    for h in range(max(0, k+l-r), min(k, l)+1):
        placements = comb(r, k) * comb(k, h) * comb(r-k, l-h)
        result += placements * sum(
            shared_mass(s, t, h, law)**n for s in signs(k) for t in signs(l)
            if not (k == h == l and s == t)
        )
    return result / (2 if k == l else 1)


@cache
def corner(s, t, law):
    """Mass of simultaneous row and column prescriptions on their k by l corner."""
    k, l = len(s), len(t)
    # Each column must pass s. Track all k partial sums for t.
    allowed = tuple((x, w) for x, w in law.words(k) if hit(s, x))
    counts = Counter({(0,)*k: 1})
    for j, coefficient in enumerate(t):
        new = Counter()
        for partial, c in counts.items():
            for x, w in allowed:
                total = tuple(a + coefficient*b for a, b in zip(partial, x, strict=True))
                if max(map(abs, total)) <= l-1-j:
                    new[total] += c*w
        counts = new
    return Fraction(counts[(0,)*k], law.total**(k*l))


def opposite(n, k, l, law):
    """Witnesses of size k on rows and size l on columns."""
    if max(k, l) > n:
        return Fraction(0)
    return comb(n, k) * comb(n, l) * sum(
        mass(s, law)**(n-l) * mass(t, law)**(n-k) * corner(s, t, law)
        for s in signs(k) for t in signs(l)
    )


@dataclass(frozen=True)
class Square:
    pairs: Fraction
    fours: Fraction
    pair_pair: Fraction
    pair_four: Fraction
    four_four: Fraction
    zero_bound: Fraction

    @property
    def singular_lower(self):
        return max(Fraction(0), self.pairs + self.fours
                   - self.pair_pair - self.pair_four - self.four_four)

    @property
    def pair_free_singular_lower(self):
        return max(Fraction(0), self.fours - self.pair_four - self.four_four
                   - self.zero_bound)


def square(n, law=Law()):
    """First and second sums for singularity and pair-free singularity."""
    if n < 1:
        raise ValueError("n must be positive")

    def joint(k, l):
        return 2*same_side(n, n, k, l, law) + (1 if k == l else 2)*opposite(n, k, l, law)

    return Square(
        2*expectation(n, n, 2, law), 2*expectation(n, n, 4, law),
        joint(2, 2), joint(2, 4), joint(4, 4),
        2*n*Fraction(law.zero, law.total)**n,
    )


@dataclass(frozen=True)
class Span:
    triples: Fraction
    triple_triple: Fraction
    copies: Fraction

    @property
    def extra_lower(self):
        return max(Fraction(0), self.triples - self.triple_triple - self.copies)


def span(n, r, law=Law()):
    """Signed triples and a lower bound for an extra sign vertex in the row span."""
    if n < 1 or not 0 <= r < n:
        raise ValueError("need 0 <= r < n")
    copies = Fraction(0)
    if r >= 3:
        for s in signs(3):
            for j in range(min(r, 4)):
                k = 3 if j < 3 else 4
                for direction in (-1, 1):
                    # Count triple hits that coincide with a row up to sign.
                    weight = sum(
                        w for x, w in law.words(k)
                        if abs(x[j]) == 1 and value(s, x[:3]) == direction*x[j]
                    )
                    copies += (1 if j < 3 else r-3) * Fraction(weight, law.total**k)**n
    return Span(
        expectation(n, r, 3, law), same_side(n, r, 3, 3, law), comb(r, 3)*copies,
    )


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("--rows", type=int, help="row count for the span, default n-1")
    parser.add_argument("--weights", nargs=3, type=int, default=(1, 0, 1),
                        metavar=("MINUS", "ZERO", "PLUS"))
    args = parser.parse_args()
    r = args.n-1 if args.rows is None else args.rows
    try:
        law = Law(*args.weights)
        b = span(args.n, r, law)
        a = square(args.n, law)
    except ValueError as exc:
        parser.error(str(exc))
    print(f"{args.n} x {args.n} square")
    print("expected pairs =", a.pairs)
    print("expected fours =", a.fours)
    print("singular probability >=", a.singular_lower)
    print("pair-free singular probability >=", a.pair_free_singular_lower)
    print(f"{r} rows of length {args.n}")
    print("expected triples =", b.triples)
    print("extra sign vertex probability >=", b.extra_lower)


if __name__ == "__main__":
    main()
