"""A finite lower bound for the probability of exact symmetric rank.

Paper 11, Section 8.3. All bounds use rational arithmetic. The last
column on the command line is a rounded logarithm for orientation.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction
from math import comb, isqrt, log2, prod


def finish(steps, q, *, diagonal):
    """Lower bound on the probability of ending at nullity zero.

    Start from a nonsingular block. At positive defect d, a decrease is
    guaranteed with probability at least 1-q**d. The remaining probability
    may go to any of the three next defects. At defect zero the next
    defect is zero or one. Use a random diagonal, or the mixed difference
    bound for a hollow block that already has at least two vertices.

    All values at each step have a common denominator so the inner loop
    needs only integer arithmetic. A state with more defect than remaining
    steps has value zero.
    """
    if steps < 0 or not 0 < q < 1:
        raise ValueError("need a nonnegative horizon and 0 < q < 1")
    u, v = q.numerator, q.denominator
    values = [1, 0, 0]
    denominator = 1
    for k in range(1, steps + 1):
        limit = min(k, steps - k)
        factor = v**max(2, limit)
        denominator *= factor
        hold = ((v - u) * v if diagonal else (v - u)**2) * (factor // v**2)
        first = hold * values[0] + (factor - hold) * min(values[:2])
        updated = [first]
        failure = factor
        for d in range(1, limit + 1):
            failure = (failure // v) * u
            worst = min(values[d - 1:d + 2])
            updated.append((factor - failure) * values[d - 1] + failure * worst)
        values = updated + [0, 0]
    return Fraction(values[0], denominator)


def hub_success(defect, count, q):
    """Probability lower bound for gaining exactly two ranks per hub."""
    if not 0 <= count <= defect or not 0 < q < 1:
        raise ValueError("need 0 <= count <= defect and 0 < q < 1")
    return prod((1 - q**d for d in range(defect - count + 1, defect + 1)), start=Fraction(1))


@dataclass(frozen=True)
class Bound:
    family: str
    active: int
    base_rank: int
    forced_zeros: int
    forced_ones: int
    conditional: Fraction
    probability: Fraction


def lower(n, t, p, *, hubs=False, free_diagonal=False, parts=None):
    """One fixed assignment of the vertices. The two events may overlap.

    The default dense hollow part count is on the square-root scale. No
    claim of optimality is made. The conditional factor is a lower bound
    for reaching rank t given the prescribed entries.
    """
    p = Fraction(p)
    if not 2 <= t <= n or not 0 < p < 1:
        raise ValueError("need 2 <= rank <= order and 0 < p < 1")
    q = max(p, 1-p)
    dense = p > Fraction(1, 2)
    if parts is not None and (not dense or free_diagonal):
        raise ValueError("the parts option is for dense hollow matrices")
    if not dense:
        h = 3 if hubs and t % 2 else 0
    elif free_diagonal:
        h = 2 if hubs and t % 2 == 0 else 1
    else:
        if parts is None:
            h = max(2, isqrt(t))
            h += (t - h) % 2 if hubs else 0
        else:
            h = parts
        if not 2 <= h <= t or (hubs and (t-h) % 2):
            raise ValueError("need 2 <= parts <= rank and even rank minus parts for hubs")
    a = (t-h) // 2 if hubs else t-h
    m = n-a
    fixed = comb(n, 2) - comb(a, 2) - (a*m if hubs else 0)
    if free_diagonal:
        # When zeros are more likely the entire diagonal is fixed at zero.
        fixed += m if dense else n
    if not dense:
        zeros = fixed - (3 if h == 3 else 0)
    elif free_diagonal:
        zeros = int(h == 2)
    else:
        size, extra = divmod(m, h)
        zeros = h * comb(size, 2) + size * extra
    ones = fixed - zeros
    if hubs:
        conditional = hub_success(m-h, a, q)
    elif dense and free_diagonal:
        conditional = finish(a, q, diagonal=True)
    elif a <= 1:
        # Empty block, or a one by one shift with nonzero entry.
        conditional = Fraction(1)
    else:
        conditional = p * finish(a-2, q, diagonal=False)
    return Bound("hubs" if hubs else "block", a, h, zeros, ones,
                 conditional, (1-p)**zeros * p**ones * conditional)


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("n", type=int)
    parser.add_argument("t", type=int, help="exact rank")
    parser.add_argument("p", type=Fraction, help="probability of one, e.g. 3/5")
    parser.add_argument("--family", choices=("block", "hubs", "both"), default="both")
    parser.add_argument("--parts", type=int, help="dense hollow multipartite base size in parts")
    parser.add_argument("--free-diagonal", action="store_true")
    args = parser.parse_args()
    try:
        bounds = [
            lower(args.n, args.t, args.p, hubs=hubs, free_diagonal=args.free_diagonal,
                  parts=args.parts)
            for hubs in (False, True)
            if args.family == "both" or (args.family == "hubs") == hubs
        ]
    except ValueError as exc:
        parser.error(str(exc))
    print("family active base-rank forced-zeros forced-ones probability-at-least -log2(bound)")
    for b in bounds:
        x = b.probability
        rational = str(x) if x.denominator.bit_length() <= 240 else "see lower()"
        cost = log2(x.denominator) - log2(x.numerator)
        print(b.family, b.active, b.base_rank, b.forced_zeros, b.forced_ones, rational, f"{cost:.6f}")


if __name__ == "__main__":
    main()
