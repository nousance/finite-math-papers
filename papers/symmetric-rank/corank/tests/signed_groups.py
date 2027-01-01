"""Finite signed-simplex checks for k=3. Only the phase comparison uses floats."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, product
from math import comb, exp, fsum, lgamma, log, log1p, pi, sqrt

from .switching import rank as matrix_rank

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

# Entries of 3T, with the modal value first.
S = (3, 0, 2, 4)
SIGNS = (1, 1, -1, -1)


def rank(rows):
    return matrix_rank(rows, None)


def compositions(s, m, minimum=1):
    for cuts in combinations(range(1, s+1-m*(minimum-1)), m-1):
        ends = (0, *cuts, s-m*(minimum-1))
        yield tuple(b-a+minimum-1 for a, b in zip(ends, ends[1:]))


def templates():
    """Set lambda K^2/(2b)=9 and test beta=1/2, 1, 2 on a common grid."""
    ordinary = {((3, 3, 3), (4,)*3)}
    signed = {
        (tuple(3+x*y for x, y in combinations(signs, 2)), (3,)*4)
        for signs in product((-1, 1), repeat=4) if sum(signs) == 0
    }
    hits = [set(), set(), set()]
    count = 0
    for m in range(1, 5):
        pairs = list(combinations(range(m), 2))
        grid = list(compositions(12, m))
        for edges in product(S, repeat=len(pairs)):
            t = [[0]*m for _ in range(m)]
            for (i, j), v in zip(pairs, edges):
                t[i][j] = t[j][i] = v
            if len(set(map(tuple, t))) < m:
                continue
            u = rank(t + [[1]*m])
            for sizes in grid:
                count += 1
                zero = sum(x*x for x in sizes)
                side = 0
                for (i, j), v in zip(pairs, edges):
                    mass = 2*sizes[i]*sizes[j]
                    if not v:
                        zero += mass
                    elif v != 3:
                        side += mass
                # Scale the normalized objective by 2*12^2.
                for idx, twice_beta in enumerate((1, 2, 4)):
                    energy = 288*u + 18*zero + twice_beta*side
                    best = min(288*6, 288*3 + 18*36 + twice_beta*108)
                    assert energy >= best
                    if energy == best:
                        hits[idx].add((edges, sizes))
    assert count == 828601
    assert hits == [signed, ordinary | signed, ordinary]
    print("Reduced weighted templates", count, "minimizers", list(map(len, hits)))


def conditional():
    """One doubled class and three singletons, with two exterior vertices."""
    labels = (0, 0, 1, 2, 3)
    block = [
        [0 if i == j else 3 + SIGNS[i]*SIGNS[j] for j in labels] for i in labels
    ]
    assert rank(block) == 3
    allowed = []
    for y in product(S, repeat=5):
        feasible = y[0] == y[1] and y[1]+y[2] == y[3]+y[4]
        assert (rank(block + [y]) == 3) == feasible
        if feasible:
            allowed.append(y)
    hist = [0]*3
    for x, y, z in product(allowed, allowed, S):
        a = [row + [i, j] for row, i, j in zip(block, x, y, strict=True)]
        a.extend([(*x, 0, z), (*y, z, 0)])
        r = rank(a)
        assert 3 <= r <= 5
        hist[r-3] += 1
        if r == 5:
            # Symmetry lets us detect relation support by deleting rows.
            assert [i for i in range(7) if rank(a[:i]+a[i+1:]) == r] == list(range(5))
    assert len(allowed) == 36 and hist == [25, 528, 4631]
    print("Exterior words", len(allowed), "counts at ranks 3 through 5", hist)


def theta(m, rate, s):
    # Sum over integer points of total s near the balanced real vector.
    center = s/m
    near = range(s//m-6, s//m+7)
    return fsum(
        exp(-rate/2 * (sum((x-center)**2 for x in xs) + (s-sum(xs)-center)**2))
        for xs in product(near, repeat=m-1)
    )


def direct(s, n, lam, h, m):
    # Divide out (n)_s and the modal edge probabilities, common to both sums.
    cost = {3: 0, 0: lam, 2: h, 4: h}
    words = [tuple(cost[x] for x in y) for y in product(S, repeat=m)
             if any(x != 3 for x in y) and (m == 3 or sum(y[:2]) == sum(y[2:]))]
    logs = []
    labeled = 0
    for sizes in compositions(s, m, 2 if m == 3 else 1):
        if m == 3:
            a, b, c = sizes
            if a > b or b > c:
                continue
            mult = 1 if a == c else 3 if a == b or b == c else 6
        else:
            a, b, c, d = sizes
            if a > b or c > d or (a, b) > (c, d):
                continue
            mult = 2**((a != b) + (c != d) + ((a, b) != (c, d)))
        labeled += mult
        within = sum(x*(x-1)//2 for x in sizes)
        between = s*(s-1)//2 - within
        crossing = fsum(exp(-sum(x*y for x, y in zip(sizes, w, strict=True))) for w in words)
        logs.append(log(mult) - sum(lgamma(x+1) for x in sizes) - lam*within
                    - (h*between if m == 4 else 0) + (n-s)*log1p(crossing))
    assert labeled == comb(s-4 if m == 3 else s-1, m-1)
    top = max(logs)
    return top + log(fsum(exp(x-top) for x in logs)) - log(6 if m == 3 else 8)


def phase():
    lam = 9
    for s in (48, 73, 98, 123):
        for shift in (0, 8*log(4/3)/3):
            h = lam/9 + shift/s
            b = log(1 + exp(-lam) + 2*exp(-h))
            n = round((s-3)**2*lam/(18*b))
            value = direct(s, n, lam, h, 4) - direct(s, n, lam, h, 3)
            guess = (s*log(4/3) - 3/8*(h-lam/9)*s*s + log(4/sqrt(6*pi*s))
                     + log(theta(4, lam-h, s)/theta(3, lam, s)))
            print(f"s={s:3} h={h:.6f} log ratio {value:.7f} predicted {guess:.7f}")
            assert abs(value-guess) < 4/s


def frames(t, weights):
    """For the upper endpoint, weights are 16 theta and g is 3 H."""
    edges = list(combinations(range(t), 2))
    for values in product((-1, 0, 1), repeat=len(edges)):
        g = [[3 * (i == j) for j in range(t)] for i in range(t)]
        for (i, j), v in zip(edges, values):
            g[i][j] = g[j][i] = v
        if not all(sum(x * w for x, w in zip(row, weights, strict=True)) == 12 for row in g):
            continue
        if all(sum(a*b*w for a, b, w in zip(g[i], g[j], weights, strict=True)) == 12*g[i][j]
               for i in range(t) for j in range(i, t)):
            yield tuple(sorted(sum(x == 0 for x in row) for row in g))


def upper_endpoint():
    assert list(frames(4, [4]*4)) == [(3,)*4]
    assert Counter(frames(5, [4]+[3]*4)) == {(1, 1, 1, 1, 4): 3}
    # With six types use the diagonal of the frame equation.
    lower = Fraction(5, 32)
    assert 6*lower + 4*lower/8 > 1
    endpoint = Fraction(5, 28)
    assert 8*endpoint == Fraction(5, 4) + endpoint
    assert 6*lower < 1 and 4*lower + 2*endpoint < 1
    print("Upper endpoint frame equations checked for k = 3")


def main():
    templates()
    conditional()
    upper_endpoint()
    phase()


if __name__ == "__main__":
    main()
