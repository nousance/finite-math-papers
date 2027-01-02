"""Fixed entry counts, and a constructive finite lower bound for graphs.

Companion to Paper 11. The entropy calculation predicts a leading
exponent. The graph command also counts a guaranteed number of labelled
graphs, using the actual dimensions and an exact binomial probability.
"""

from argparse import ArgumentParser
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations
from math import ceil, comb, fsum, isqrt, log2
from random import Random

from exact_mass import finish, hub_success
from principal_blocks import independent_rows


def allocate(caps, total):
    """Maximize entropy among nonnegative real allocations of a given sum."""
    caps = tuple(map(Fraction, caps))
    total = Fraction(total)
    if not caps or min(caps) < 0 or total < 0 or total > sum(caps):
        raise ValueError("invalid counts or total")
    left = total
    for i, cap in enumerate(sorted(caps)):
        level = left / (len(caps) - i)
        if level <= cap:
            return tuple(min(x, level) for x in caps)
        left -= cap
    raise AssertionError("unreachable")


def entropy(counts):
    """Bits per position, with zero terms omitted."""
    total = sum(counts)
    return fsum(float(x / total) * log2(total / x) for x in counts if x)


def prediction(n, t, counts):
    if not 2 <= t <= n or len(counts) < 2 or sum(counts) != comb(n, 2):
        raise ValueError("need 2 <= rank <= order and counts summing to n choose 2")
    free = min(Fraction(comb(n, 2)), Fraction(max(4*t*t, 4*n*t-t*t), 8))
    target = allocate(counts, free)
    return target, float(free) * entropy(target)


def balanced(n, h):
    size, extra = divmod(n, h)
    return (size + 1,) * extra + (size,) * (h-extra)


def background(b, h, joins, target):
    """Closest complete multipartite edge count, then add entire joins."""
    def candidates():
        for large in range(b-h+1, (b+h-1)//h - 1, -1):
            parts = (large, *balanced(b-large, h-1))
            inside = comb(b, 2) - sum(comb(x, 2) for x in parts)
            yield inside, parts, 0
        for j in range(1, joins+1):
            yield inside + b*j, parts, j
    return min(candidates(), key=lambda x: abs(x[0] - target))


@dataclass(frozen=True)
class Plan:
    n: int
    rank: int
    edges: int
    w: int
    hubs: bool
    active: int
    parts: tuple[int, ...]
    joined: int
    forced: int
    free: int
    p: Fraction

    @property
    def window(self):
        need = self.edges - self.forced
        return max(0, need - self.w**2), min(self.free, need - self.w)


def plan(n, t, m, w, *, hubs=False, h=None, p=None):
    """Plan a single placement. The final 2w vertices adjust the edge count."""
    target, _ = prediction(n, t, (m, comb(n, 2)-m))
    r = t - 2*w
    if h is None:
        h = min(r, max(2, isqrt(n)))
        if hubs and (r-h) % 2:
            h += 1
    if w < 0 or not 2 <= h <= r or (hubs and (r-h) % 2):
        raise ValueError("need w >= 0, 2 <= parts <= t-2w, and even t-parts for hubs")
    active = (r-h)//2 if hubs else r-h
    b = n - 2*w - active
    free = comb(active, 2) + (active*b if hubs else 0)
    want = m - free*target[0]/sum(target) - Fraction(w*w + w, 2)
    forced, parts, joined = background(b, h, 0 if hubs else active, want)
    if p is None:
        center = m - forced - Fraction(w*w+w, 2)
        p = max(Fraction(1, 16), min(Fraction(15, 16), center/free)) if free else Fraction(1, 2)
    p = Fraction(p)
    if not 0 < p < 1:
        raise ValueError("need 0 < p < 1")
    return Plan(n, t, m, w, hubs, active, parts, joined, forced, free, p)


def success(s):
    """Lower bound for hitting the target rank, without a count condition."""
    a, p = s.active, s.p
    q = max(p, 1-p)
    if s.hubs:
        return hub_success(sum(s.parts)-len(s.parts), a, q)
    if a < 2:
        return Fraction(int(a == 0 or s.joined == 1))
    return p * finish(a-2, q, diagonal=False)


def guaranteed(s):
    """Count labelled graphs guaranteed by this placement using exact arithmetic.

    Subtract all probability outside the edge window from the rank bound.
    Divide by the largest probability of one assignment inside that window.
    Every successful assignment gives at least one different labelled graph.
    """
    low, high = s.window
    if low > high:
        return 0
    u, d = s.p.numerator, s.p.denominator
    v = d - u
    weight = u**low * v**(s.free-low)
    biggest = weight if u <= v else u**high * v**(s.free-high)
    inside = term = comb(s.free, low) * weight
    for i in range(low, high):
        term = term * (s.free-i) * u // ((i+1)*v)
        inside += term
    mass = inside - (1-success(s)) * d**s.free
    return max(0, ceil(mass / biggest))


def reserve(start, w, edges):
    """An invertible hollow 2w-block with exactly the requested edge count."""
    if w < 0 or not w <= edges <= w*w:
        raise ValueError("need w <= edges <= w squared")
    left = range(start, start+w)
    diagonal = [(i, i+w) for i in left]
    optional = [edge for i, j in combinations(left, 2) for edge in ((i, j), (i, j+w))]
    return diagonal + optional[:edges-w]


def core_edges(s):
    """Return a disjoint list of fixed edges and a list of free positions."""
    a = s.active
    groups = [j for j, size in enumerate(s.parts) for _ in range(size)]
    fixed, free = [], []
    for i, j in combinations(range(a+len(groups)), 2):
        if j < a or (i < a and s.hubs):
            free.append((i, j))
        elif i < a:
            if i < s.joined:
                fixed.append((i, j))
        elif groups[i-a] != groups[j-a]:
            fixed.append((i, j))
    return fixed, free


def realize(s, chosen):
    """Complete one assignment, or return None if the count or rank misses."""
    fixed, free = core_edges(s)
    if len(chosen) != len(free) or any(x not in (0, 1) for x in chosen):
        raise ValueError("need one bit per free edge")
    active = [edge for edge, take in zip(free, chosen, strict=True) if take]
    low, high = s.window
    if not low <= len(active) <= high:
        return None
    extra = reserve(s.n-2*s.w, s.w, s.edges-len(fixed)-len(active))
    matrix = [[0]*s.n for _ in range(s.n)]
    for i, j in fixed + active + extra:
        matrix[i][j] = matrix[j][i] = 1
    if sum(map(sum, matrix)) != 2*s.edges:
        raise AssertionError("edge total changed")
    if len(independent_rows(matrix)) != s.rank:
        return None
    return matrix


def witness(s, attempts, seed):
    rng = Random(seed)
    for _ in range(attempts):
        bits = [rng.randrange(s.p.denominator) < s.p.numerator for _ in range(s.free)]
        matrix = realize(s, bits)
        if matrix is not None:
            return matrix
    return None


def main():
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("order", type=int)
    parser.add_argument("rank", type=int)
    parser.add_argument("counts", type=int, nargs="+", help="one count per symbol, or edges alone")
    parser.add_argument("--reserve", type=int, metavar="W", help="try a graph with 2W reserved vertices")
    parser.add_argument("--parts", type=int)
    parser.add_argument("--hubs", action="store_true")
    parser.add_argument("--p", type=Fraction, help="auxiliary free-edge probability")
    parser.add_argument("--witness", type=int, metavar="TRIES", help="write a verified adjacency matrix")
    parser.add_argument("--seed", type=int, default=2026)
    args = parser.parse_args()
    n, t, counts = args.order, args.rank, args.counts
    graph = len(counts) == 1
    if graph:
        counts.append(comb(n, 2)-counts[0])
    try:
        x, exponent = prediction(n, t, counts)
        if args.reserve is None:
            if args.witness is not None or args.parts is not None or args.hubs or args.p is not None:
                raise ValueError("graph construction requires --reserve W")
        elif not graph:
            raise ValueError("for construction supply just the number of edges")
        else:
            s = plan(n, t, counts[0], args.reserve, hubs=args.hubs, h=args.parts, p=args.p)
            if args.witness is not None:
                matrix = witness(s, args.witness, args.seed)
                if matrix is None:
                    parser.error("no witness in this run, which does not imply impossibility")
                for row in matrix:
                    print("".join(map(str, row)))
                return
    except ValueError as exc:
        parser.error(str(exc))
    print("allocation", *(str(v) for v in x))
    print(f"leading count bits {exponent:.6f}")
    print(f"leading cost bits {sum(counts)*entropy(counts)-exponent:.6f}")
    if args.reserve is not None:
        bound = guaranteed(s)
        print("active", s.active, "parts", *s.parts, "full joins", s.joined)
        print("forced core edges", s.forced, "free positions", s.free, "window", *s.window, "p", s.p)
        print("guaranteed labelled graphs", bound if bound.bit_length() < 600 else f">= 2^{bound.bit_length()-1}")


if __name__ == "__main__":
    main()
