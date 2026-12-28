"""Exact coefficients of the unbiased transition polynomial in Section 18.

Run with Python 3.10 or later. No floating-point arithmetic or external packages.
"""

from argparse import ArgumentParser
from collections import Counter
from fractions import Fraction
from math import factorial, prod


def transition(d):
    """Return {active size: coefficient} of P_d in quadratic arithmetic time."""
    if d < 1:
        raise ValueError("defect must be positive")
    # T(r,k,j) counts k unordered blocks of size >= 2 and j named nonempty
    # blocks on r labels. Retain only two prior totals r in the recurrence.
    older = Counter()
    previous = Counter({(0, 0): 1})
    polynomial = Counter()
    for r in range(1, 2*d + 1):
        current = Counter()
        for k in range(min(r//2, d-1) + 1):
            for j in range(3):
                current[k, j] = (
                    (k+j) * previous[k, j]
                    + (r-1) * older[k-1, j]
                    + j * previous[k, j-1]
                )
        k = r-d-1
        if k >= 0:
            a = Fraction(2**d * current[k, 2], factorial(r))
            polynomial[r+1] += a
            polynomial[r+2] += a
        older, previous = previous, current
    return dict(polynomial)


def block_sizes(total, smallest=1):
    """Integer partitions of the total defect, yielding the corresponding sizes."""
    if not total:
        yield ()
    for loss in range(smallest, total+1):
        for rest in block_sizes(total-loss, loss):
            yield (loss+1, *rest)


def from_blocks(d):
    """Slower count by marked copy blocks, independent of the recurrence."""
    if d < 1:
        raise ValueError("defect must be positive")
    result = Counter()
    for blocks in block_sizes(d+1):
        s = sum(blocks)
        multiplicities = Counter(blocks)
        # One middle label, or a marked pair and a distinct second block.
        marks = sum(b * (2**(b-2) - 1) for b in blocks)
        marks += multiplicities[2] * (sum(2**b - 2 for b in blocks) - 2)
        denominator = (
            prod(map(factorial, blocks)) * prod(map(factorial, multiplicities.values()))
        )
        result[s] += Fraction(marks * 2**(d+1), denominator)
    return dict(result)


def profile(d, x):
    """Return the last limiting profile at exp(-y)=x, using exact input."""
    if not isinstance(x, (int, Fraction)) or x <= 0:
        raise ValueError("x must be a positive integer or Fraction")
    return sum(a * x**(s-2) for s, a in transition(d).items())


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("d", type=int, help="fixed positive defect")
    parser.add_argument("--x", type=Fraction, help="evaluate the limit at positive x = exp(-y)")
    parser.add_argument("--check", action="store_true", help="also enumerate block shapes (slower)")
    args = parser.parse_args()
    if args.d <= 0 or (args.x is not None and args.x <= 0):
        parser.error("d and x must be positive")
    coefficients = transition(args.d)
    if args.check and coefficients != from_blocks(args.d):
        raise ArithmeticError("the two counts disagree")
    print("active_size  coefficient  on_fixed_labels")
    for s, a in sorted(coefficients.items()):
        print(s, a, a * factorial(s), sep="  ")
    if args.x is not None:
        print("limiting profile =", profile(args.d, args.x))
