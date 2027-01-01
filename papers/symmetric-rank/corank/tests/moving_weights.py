"""Zero columns and a proportional group under changing masses.

The first controls use exact integer weights. The last comparison evaluates
an explicit sum numerically, including the small terms away from the maximum.
It is not a finite-size estimate on the probability of rank loss.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, exp, fsum, lgamma, log, log1p, prod, sqrt

from .switching import rank


def normal(word):
    x = next((x for x in word if x), 0)
    return tuple(Fraction(y, x) for y in word) if x else ()


def word_masses(r, weights):
    masses = Counter()
    for word in product(weights, repeat=r):
        if sum(bool(x) for x in word) >= 2:
            masses[normal(word)] += prod(weights[x] for x in word)
    return {line: mass + weights[0]**r for line, mass in masses.items()}


def grouped(r, weights, outside):
    """Only for the alphabet 0,1,2. Sum by counts, with no repeated lines."""
    q, p, z = (weights[i] for i in range(3))
    total = 0
    for m in range(2, r+1):
        equal = q**r + q**(r-m)*(p**m + z**m)
        mixed = sum(
            comb(m, j)*(q**r + q**(r-m)*p**j*z**(m-j))**outside
            for j in range(1, m)
        )
        total += comb(r, m)*(equal**outside + mixed)
    return total


def enumerate_events(n, weights):
    """Test line overlaps and all support-dependent event probabilities."""
    vertices = range(n)
    pairs = tuple(combinations(vertices, 2))
    total = sum(weights.values())
    tables = {r: word_masses(r, weights) for r in range(2, n+1)}
    sets = {r: tuple(combinations(vertices, r)) for r in tables}
    expected = {}
    for r, table in tables.items():
        free = total**comb(n-r, 2)
        corner = weights[0]**comb(r, 2)
        for J in sets[r]:
            for line, mass in table.items():
                expected[J, line] = corner*mass**(n-r)*free
    observed = Counter()
    visits = Counter()
    for word in product(weights, repeat=len(pairs)):
        rows = [[0]*n for _ in vertices]
        for (i, j), x in zip(pairs, word, strict=True):
            rows[i][j] = rows[j][i] = x
        weight = prod(weights[x] for x in word)
        loss = n - rank(rows, None)
        zeros = sum(not any(row) for row in rows)
        for r, table in tables.items():
            events = comb(zeros, r-1)
            for J in sets[r]:
                if any(rows[i][j] for i, j in combinations(J, 2)):
                    continue
                restrictions = {normal([row[i] for i in J]) for row in rows} - {()}
                for line in table if not restrictions else restrictions:
                    if line in table and restrictions <= {line}:
                        observed[J, line] += weight
                        events += 1
            if events:
                assert loss >= r-1+int(events > 1)
                visits["intersections"] += int(events > 1)
        visits["matrices"] += 1
    assert observed == expected
    visits["line_events"] = len(expected)
    return visits


def tie_counterexample():
    # The sole exact mode is 1. The opposite pair at this splitting tie
    # costs almost exactly the same as the identical pair.
    for n in (10, 100, 1000, 10000):
        a, b, q = 2*n*n+5, 2*n*n-5, n*n
        w = word_masses(2, {0: q, 1: a, -1: b})
        same, opposite = w[(1, 1)], w[(1, -1)]
        assert same == q*q+a*a+b*b and opposite == q*q+2*a*b
        assert same-opposite == 100
        assert Fraction((n-2)*(same-opposite), same) < Fraction(12, n**3)

def root(decreasing, low, high):
    assert decreasing(low) > 0 > decreasing(high)
    for _ in range(64):
        m = (low + high)/2
        if decreasing(m) > 0:
            low = m
        else:
            high = m
    return (low + high)/2


def optimum(q, t, gamma):
    def first(x):
        return t*(log1p(-x)-log(x)) + (1-t)*gamma/(1+exp(-gamma*x))

    x = root(first, 0.01, 1-1e-14)
    l = 1/(1+exp(-gamma*x))
    curvature = t/(x*(1-x)) - (1-t)*gamma**2*l*(1-l)
    slope = (1-t)*x*l
    value = -t*(x*log(x)+(1-x)*log1p(-x)) + (1-t)*log(q*(1+exp(gamma*x)))
    assert curvature > 0
    return value, x, curvature, slope


def finite(q, n, r, gamma):
    # Log odds of m identical nonzero positions and r-m zero positions
    # in the line sum, relative to a set of r-1 zero columns.
    alpha = (1-q-q*exp(gamma/r))/q
    assert 0 < alpha < 1
    def term(m):
        return (lgamma(r+1) - lgamma(m+1) - lgamma(r-m+1)
                + (n-r)*log(q*(1+exp(gamma*m/r)+alpha**m)))

    logs = [term(m) for m in range(2, r+1)]
    top = max(logs)
    values = [exp(z-top) for z in logs]
    mass = fsum(values)
    mean = fsum(m*w for m, w in enumerate(values, 2))/mass
    var = fsum((m-mean)**2*w for m, w in enumerate(values, 2))/mass
    return log((n-r+1)/r) + top + log(mass), mean/r, var/r


def moving_tie():
    q, t = .45, 1/20
    critical = root(lambda g: -optimum(q, t, g)[0], 0, log(1/q-1))
    value, x, curvature, slope = optimum(q, t, critical)
    assert abs(value) < 1e-14 and .5 < x < 1
    limit = log((1-t)/t) + .5*log(t/(x*(1-x)*curvature))
    print(f"Critical parameter {critical:.10f}, copy fraction {x:.10f},"
          f" scaled variance {t/curvature:.10f}, log prefactor {limit:.10f}")
    for target in (-2, 0, 2):
        offset = (target-limit)/slope
        for r in (200, 2000, 20000):
            n = 20*r
            gamma = critical + offset/n
            odds, mean, var = finite(q, n, r, gamma)
            assert abs(odds-target) < 12/r
            assert abs(mean-x) < 4/r
            assert abs(var-t/curvature) < 4/r
            print(f"Target {target:2}, r = {r:5}, log ratio {odds:.9f},"
                  f" mean/r {mean:.9f}, variance/r {var:.9f}")


def rare_transition():
    # A two-copy term competes with the large cluster while both are rare.
    q, t = .45, 1/100
    alpha = 1/q-2
    rate = (1-t)*log(q*(2+alpha**2))
    critical = root(lambda g: rate-optimum(q, t, g)[0], 0, log(1/q-1))
    _, x, curvature, slope = optimum(q, t, critical)
    correction = 2*(1-t)*(1-alpha)*critical/(t*(2+alpha**2))
    z = correction-log(2)-.5*log(t/(x*(1-x)*curvature))
    print(f"Pair threshold {critical:.10f}, bulk fraction {x:.10f}")
    for r in (2000, 20000, 200000):
        n = 100*r
        gamma = critical+(2*log(r)+z)/(n*slope)
        odds, mean, var = finite(q, n, r, gamma)
        a = (1-q-q*exp(gamma/r))/q
        pair = (log((n-r+1)/r) + log(comb(r, 2))
                + (n-r)*log(q*(1+exp(2*gamma/r)+a*a)))
        share = exp(pair-odds)
        assert abs(share-.5) < 30/r
        assert abs(mean-x*.5) < 32/r
        assert abs(var/r-x*x*.25) < 32/r
        print(f"r = {r:6}, pair share {share:.9f}, mean/r {mean:.9f},"
              f" variance/r² {var/r:.9f}")


def main():
    stats = Counter()
    for weights in ({0: 5, 1: 6, 2: 3}, {0: 4, 1: 5, -1: 5}):
        for n in (2, 3, 4):
            stats += enumerate_events(n, weights)
    assert stats["intersections"] > 0
    print("Exact controls", dict(stats))
    weights = {0: 29, 1: 31, 2: 7}
    for r in range(2, 9):
        table = word_masses(r, weights)
        for outside in (0, 1, 2, 9, 14):
            assert sum(x**outside for x in table.values()) == grouped(r, weights, outside)
    print("Grouped and direct line sums agree on 35 cases")
    tie_counterexample()
    moving_tie()
    rare_transition()


if __name__ == "__main__":
    main()
