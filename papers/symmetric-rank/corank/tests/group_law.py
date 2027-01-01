"""Exact finite controls and numerical checks for How a dense random graph loses rank.

The exact checks concern individual events, intersections, partition counts and
the greedy coding estimate. Small graphs need not be in the asymptotic regime.
The last two checks use floating point only to illustrate the limiting formulas.
"""
from collections import Counter
from itertools import combinations, product
from math import comb, exp, factorial, fsum, lgamma, log, log1p, prod

from .switching import rank


def collections(indices):
    """All unordered families of disjoint groups of size at least two."""
    if not indices:
        yield ()
        return
    first, *rest = indices
    yield from collections(rest)
    for size in range(1, len(rest) + 1):
        for others in combinations(rest, size):
            keep = [j for j in rest if j not in others]
            for tail in collections(keep):
                yield ((first, *others), *tail)


def exact_weight(n, sizes, weights):
    outside = n - sum(sizes)
    within = sum(comb(s, 2) for s in sizes)
    between = sum(a*b for a, b in combinations(sizes, 2))
    common = prod(sum(w**s for w in weights.values()) for s in sizes)
    return (weights[0]**within * weights[1]**between * common**outside
            * sum(weights.values())**comb(outside, 2))


def compositions(d, m):
    if m == 1:
        yield (d,)
        return
    for x in range(1, d-m+2):
        for tail in compositions(d-x, m-1):
            yield x, *tail


def by_sizes(n, d, m, weights):
    total = 0
    for xs in compositions(d, m):
        sizes = tuple(x + 1 for x in xs)
        denom = factorial(n-d-m)*prod(factorial(s) for s in sizes)
        count, rem = divmod(factorial(n), denom)
        assert rem == 0
        total += count * exact_weight(n, sizes, weights)
    result, rem = divmod(total, factorial(m))
    assert rem == 0
    return result


def greedy(rows):
    """A representative choice with small deficit, using integer arithmetic."""
    n = len(rows)
    rest = set(range(n))
    groups = []
    while rest:
        v = min(rest, key=lambda i: (sum(rows[i][j] != 1 for j in rest), i))
        group = tuple(sorted(j for j in rest if rows[v][j] != 1))
        groups.append(group)
        rest.difference_update(group)
    w = len(groups)
    cross = sum(
        rows[i][j] != 1 for x, y in combinations(groups, 2) for i in x for j in y
    )
    internal = sum(rows[i][j] == 1 for x in groups for i, j in combinations(x, 2))
    z = sum(rows[i][j] != 1 for i, j in combinations(range(n), 2))
    twice_wr = 2*w*z - n*n + n*w
    assert cross >= 2*internal
    assert twice_wr == 2*w*(cross-internal) + w*sum(len(x)**2 for x in groups) - n*n
    large = [x for x in groups if 2*w*len(x) >= n]
    assert (w-len(large))*n*n <= 4*w*twice_wr
    for selected in product(*large):
        bad = sum(rows[i][j] != 1 for i, j in combinations(selected, 2))
        missing = sum(
            rows[i][j] != 1 for i, group in zip(selected, large, strict=True)
            for j in range(n) if j not in group
        )
        if n*n*bad + n*w*missing <= 8*cross*w*w:
            return w
    raise AssertionError(rows)


def check_order(n, weights):
    families = [v for v in collections(list(range(n))) if v]
    assert len(set(families)) == len(families)
    expected = {}
    grouped = Counter()
    # For event detection it is enough to test the least vertex of each group
    # against its members, then the edges between those chosen vertices.
    tests = []
    for family in families:
        sizes = tuple(map(len, family))
        d, m = sum(sizes) - len(sizes), len(sizes)
        expected[family] = exact_weight(n, sizes, weights)
        grouped[d, m] += expected[family]
        pairs = tuple((x[0], i) for x in family for i in x[1:])
        edges = tuple(combinations((x[0] for x in family), 2))
        tests.append((family, d, pairs, edges))
    for (d, m), mass in grouped.items():
        assert mass == by_sizes(n, d, m, weights)
    edges = tuple(combinations(range(n), 2))
    rows = [[0]*n for _ in range(n)]
    observed = Counter()
    stats = Counter(families=len(families), counts=len(grouped))
    total = 0
    for word in product(weights, repeat=len(edges)):
        for (i, j), c in zip(edges, word, strict=True):
            rows[i][j] = rows[j][i] = c
        dim = rank(rows, None)
        w = greedy(rows)
        assert w == 1 or w <= dim
        multiplicity = Counter()
        mass = prod(weights[c] for c in word)
        total += mass
        for family, d, pairs, between in tests:
            if any(rows[i] != rows[j] for i, j in pairs):
                continue
            if any(rows[i][j] != 1 for i, j in between):
                continue
            observed[family] += mass
            multiplicity[d] += 1
        for d, r in multiplicity.items():
            assert n-dim >= d + int(r > 1)
            stats["overlap"] += int(r > 1)
        stats["matrices"] += 1
    assert total == sum(weights.values())**len(edges)
    assert observed == expected
    return stats

def central_coefficient(terms, power):
    """Coefficient at sum zero in a symmetric range of Laurent exponents."""
    result = [1.0]
    for _ in range(power):
        nxt = [0.0]*(len(result)+len(terms)-1)
        for i, a in enumerate(result):
            for j, b in enumerate(terms):
                nxt[i+j] += a*b
        result = nxt
    return result[len(result)//2]


def correction(m, width):
    # The absent-edge penalty is log(2). With m/a fixed the correction
    # does not disappear. Linear tilts cancel when the deviations sum to zero.
    a = 4*m
    ys = range(-width, width+1)
    gaussian = [2.0**(-y*y/2) for y in ys]
    v = fsum(y*y*p for y, p in zip(ys, gaussian, strict=True)) / fsum(gaussian)
    weighted = [
        p * exp(lgamma(a+2)-lgamma(a+y+2)+y*log(a+1.5))
        for y, p in zip(ys, gaussian, strict=True)
    ]
    direct = central_coefficient(weighted, m) / central_coefficient(gaussian, m)
    return direct, exp(-m*v/(2*a))


def first_change(d, n=None):
    """Use order nearest the estimated switch for p=2/3, comparing one and two groups."""
    b, lam = log(1.5), log(2)
    def variance(a):
        # Integer and half-integer means both have tilt zero by reflection.
        ys = [x-a for x in range(int(a)-18, int(a)+20)]
        return (fsum(t*t*exp(-lam*t*t/2) for t in ys)
                / fsum(exp(-lam*t*t/2) for t in ys))

    def theta2():
        return fsum(exp(-lam*(x-d/2)**2) for x in range(-25, d+26))

    def refined(N, radius=20):
        w = [(x-d/2, exp(-lam*(x-d/2)**2))
             for x in range(d//2-radius, d//2+radius+2)]
        mass = fsum(p for _, p in w)
        nu = fsum(y**2*p for y, p in w)/mass
        var = fsum((y*y-nu)**2*p for y, p in w)/mass
        base = (lam*d*d/4 - b*(N-2) + log((N-1)/2) + lgamma(d+2)
                - 2*lgamma(d/2+2) + log(mass))
        return base - 2*nu/d + 2*(3*nu+var)/d**2

    def group_log(x, N):
        return (N-2)*log1p(2.0**(-x-1)) - lgamma(x+2)

    def predicted(N):
        return (lam*d*d/4 - b*(N-2) + log((N-1)/2) + lgamma(d+2)
                - 2*lgamma(d/2+2) + log(theta2())
                + (variance(d) - 4*variance(d/2))/(2*d))

    def direct(N):
        # Common placement and vertex factors are divided out before summation.
        logs = [group_log(x, N) + group_log(d-x, N) - lam*(x-d/2)**2
                for x in range(1, d)]
        t = max(logs)
        return (lam*d*d/4 - b*(N-2) + log((N-1)/2) + lgamma(d+2)
                - (N-1)*log1p(2.0**(-d-1)) + t + log(fsum(exp(y-t) for y in logs)))

    start = lam*d*d/(4*b)
    N = round(start + predicted(start)/b) if n is None else n-d
    assert abs(refined(N)-refined(N, 28)) < 1e-11
    return N+d, direct(N), predicted(N), refined(N)


def main():
    stats = Counter()
    for weights, last in (({0: 1, 1: 2}, 6), ({0: 6, 1: 9, -1: 5}, 4)):
        for n in range(1, last+1):
            stats += check_order(n, weights)
    assert stats["overlap"]
    print("Finite controls", dict(stats))
    for m in (8, 16, 32, 64):
        ratio, guess = correction(m, 14)
        check, _ = correction(m, 18)
        assert abs(ratio-check) < 1e-10
        assert abs(ratio-guess) < .4/m
        print(f"m = {m:2}, factorial ratio {ratio:.8f}, approximation {guess:.8f}")
    lam, b = log(2), log(1.5)
    delta = log1p(2**(-7/8))-b
    gain = (31*lam/96)/8-lam*delta
    assert 0 < delta < b and gain > 0.00737 and 500*gain/2 > 4*b
    print(f"Tilt increment {delta:.8f}, gain before remainders {gain:.8f}")
    for d in (239, 240, 241):
        n, value, guess, sharp = first_change(d, 25277)
        print(f"Fixed n = {n}, d = {d}, log odds {value:.6f}, approximation {guess:.6f}, refined {sharp:.9f}")
        assert abs(value-guess) < 5/d
        assert abs(value-sharp) < 2.3e-6
    for d in (60, 61, 120, 121, 240, 241, 480, 481):
        n, value, guess, sharp = first_change(d)
        assert abs(value-guess) < 5/d
        assert abs(value-sharp) < 80/d**3
        print(f"d = {d:3}, n = {n:6}, direct log odds {value:.6f}, approximation {guess:.6f}, refined {sharp:.9f}")


if __name__ == "__main__":
    main()
