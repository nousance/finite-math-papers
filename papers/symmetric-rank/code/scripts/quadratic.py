"""Construct a hollow symmetric or alternating matrix from a primitive relation.

Give the order, the alphabet and corresponding integer coefficients. The
coefficients sum to one over the integers and the weighted letters sum to
zero in the output field. Indices start at zero. For example,

    python3 quadratic.py 16 --alphabet=1,2 --relation=2,-1 --corner 8
    python3 quadratic.py 1000000000000 --alphabet=1,3 --relation=-1,2 \\
        --prime 5 --alternating --entry 205 970123456
"""

from argparse import ArgumentParser, RawDescriptionHelpFormatter
from fractions import Fraction
from math import isqrt


def _is_prime(n):
    if n >= 2**31:
        raise ValueError("this trial-division demo uses primes below 2^31")
    return n >= 2 and all(n % i for i in range(2, isqrt(n) + 1))


def _next_prime(n):
    while not _is_prime(n):
        n += 1
    return n


def _radices(n, w):
    """Build from the right. A digit with d successors needs 2wd slopes."""
    if n == 1 or not w:
        return ()
    goal = isqrt(n - 1) + 1
    tail = []
    size = 1
    while size * max(2, 2 * w * len(tail)) <= goal:
        q = _next_prime(max(2, 2 * w * len(tail)))
        if size * q > goal:
            break
        tail.append(q)
        size *= q
    # Enlarge the most significant digit just enough to cover n labels.
    # A lone digit needs no evaluations and hence no prime.
    size //= tail.pop()
    top = (goal + size - 1) // size
    return (_next_prime(top) if tail else top, *reversed(tail))


def _projection(x, q, slope):
    u, v = divmod(x, q)
    return (u + v * slope) % q


class Quadratic:
    """Random access to the principal n by n matrix in lexicographic order."""

    def __init__(self, n, alphabet, relation, *, prime=None, alternating=False):
        if type(n) is not int or n < 1:
            raise ValueError("the order must be a positive integer")
        if prime is not None and (type(prime) is not int or not _is_prime(prime)):
            raise ValueError("the output modulus must be prime")
        letters = tuple(Fraction(x) for x in alphabet)
        if prime is not None:
            if any(x.denominator % prime == 0 for x in letters):
                raise ValueError("a denominator vanishes in the output field")
            letters = tuple(x.numerator * pow(x.denominator, -1, prime) % prime for x in letters)
        z = tuple(relation)
        if not letters or len(set(letters)) != len(letters):
            raise ValueError("give distinct letters in the output field")
        if len(letters) != len(z) or not all(type(a) is int for a in z) or sum(z) != 1:
            raise ValueError("give one integer per letter, summing to one")
        total = sum(a*x for a, x in zip(z, letters))
        if (total if prime is None else total % prime) != 0:
            raise ValueError("the weighted letters must sum to zero in the output field")

        self.n = n
        self.prime = prime
        self.alternating = alternating
        # Anchor at a largest coefficient in absolute value to use fewer slots.
        anchor = max(range(len(z)), key=lambda i: abs(z[i]))
        self.anchor = letters[anchor]
        self._runs = [
            (letters[i], abs(a), -1 if a > 0 else 1)
            for i, a in enumerate(z) if a and i != anchor
        ]
        self.width = sum(length for _, length, _ in self._runs)
        self.radices = _radices(n, self.width)

    def rank_cap(self):
        """Sum the row-type bounds for the pieces of both bits of each slot."""
        cost, suffix = 0, 1
        for q in reversed(self.radices):
            # Earlier projections cost a factor q. Stopping here costs q²
            # times 1 for this digit or the size of a later target digit.
            cost = q * cost + q*q * suffix
            suffix += q*q
        return min(self.n, 2*self.width*cost)

    def _digits(self, index):
        digits = []
        for q in reversed(self.radices):
            index, digit = divmod(index, q*q)
            digits.append(digit)
        return digits[::-1]

    def _slot(self, index):
        for letter, length, sign in self._runs:
            if index < length:
                return letter, sign
            index -= length
        raise AssertionError("slot outside relation")

    def _upper(self, x, y):
        first = next(i for i, (u, v) in enumerate(zip(x, y)) if u != v)
        if first == len(x) - 1:
            return self.anchor
        # The first differing digit contributes the anchor. Solve for the
        # only slope that could keep a later term from cancelling.
        q = self.radices[first]
        u, v = divmod(x[first], q)
        r, s = divmod(y[first], q)
        if v == s:
            return self.anchor
        slope = (r - u) * pow(v - s, -1, q) % q
        target = first + 1 + slope // (2 * self.width)
        if target >= len(x) or x[target] == y[target]:
            return self.anchor
        slot = (slope // 2) % self.width
        letter, sign = self._slot(slot)

        def direction(i):
            # Only used on unequal digits.
            return -1 if self.alternating and x[i] > y[i] else 1

        def bit(side):
            for i in range(first, target):
                q = self.radices[i]
                plus = 2*((target-i-1)*self.width + slot)
                z = plus + (side == -1)
                if _projection(x[i], q, z) != _projection(y[i], q, z):
                    agree = _projection(x[i], q, plus) == _projection(y[i], q, plus)
                    return direction(i) == 1 - 2 * agree
            return sign * direction(target) == side

        # On an upper entry the two bits can agree or give a difference of +1.
        difference = bit(1) - bit(-1)
        if difference not in (0, 1):
            raise ArithmeticError("invalid first-disagreement value")
        return letter if difference else self.anchor

    def entry(self, i, j):
        """Return one entry without constructing any row, column or slot list."""
        if not all(type(x) is int and 0 <= x < self.n for x in (i, j)):
            raise ValueError("index outside matrix")
        if i == j or not self.width:
            return 0
        x, y = self._digits(min(i, j)), self._digits(max(i, j))
        value = self._upper(x, y)
        if self.alternating and i > j:
            return -value if self.prime is None else -value % self.prime
        return value


def main():
    parser = ArgumentParser(description=__doc__, formatter_class=RawDescriptionHelpFormatter)
    parser.add_argument("n", type=int)
    parser.add_argument("--alphabet", required=True, help="comma-separated rational letters")
    parser.add_argument("--relation", required=True, help="comma-separated integer coefficients")
    parser.add_argument("--prime", type=int, help="prime below 2^31, default field is the rationals")
    parser.add_argument("--alternating", action="store_true", help="negate below the diagonal")
    parser.add_argument("--entry", nargs=2, metavar=("I", "J"), type=int, action="append",
                        help="print this zero-based entry (repeatable)")
    parser.add_argument("--corner", type=int, default=0, help="print a leading square of this order")
    args = parser.parse_args()
    try:
        matrix = Quadratic(args.n, args.alphabet.split(","), map(int, args.relation.split(",")),
                           prime=args.prime, alternating=args.alternating)
        if not 0 <= args.corner <= args.n:
            raise ValueError("corner size outside matrix")
        field = f"F_{matrix.prime}" if matrix.prime else "Q"
        rule = "alternating" if matrix.alternating else "symmetric"
        print(f"order {matrix.n}, {rule} over {field}")
        print(f"anchor {matrix.anchor}, slots {matrix.width}, digit radices {matrix.radices}")
        print(f"rank at most {matrix.rank_cap()}")
        for i, j in args.entry or ():
            print(f"[{i},{j}] = {matrix.entry(i, j)}")
        for i in range(args.corner):
            print(*(matrix.entry(i, j) for j in range(args.corner)))
    except (ValueError, ZeroDivisionError) as exc:
        parser.error(str(exc))


if __name__ == "__main__":
    main()
