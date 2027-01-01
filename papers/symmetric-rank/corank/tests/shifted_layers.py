"""Exact finite checks for truncated primary components and arbitrary diagonals."""
from collections import Counter
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product

from .layer_paths import corner, det, extra_matrices, layers, matrices

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def valuation(q, p):
    if not q:
        return 10_000

    def order(x):
        v = 0
        while x % p == 0:
            x //= p
            v += 1
        return v

    return order(q.numerator) - order(q.denominator)


def eliminate(a, p, z, stats):
    """DVR elimination independent of the gcd-of-minors height calculation."""
    m = len(a)
    if not m:
        return 0
    b = min(valuation(x, p) for row in a for x in row)
    assert b >= 0
    if b >= z:
        return m
    pivot = min(
        (tuple(sorted({i,j})) for i, j in product(range(m), repeat=2)
         if valuation(a[i][j], p) == b), key=len,
    )
    if len(pivot) == 1:
        i, = pivot
        inverse = ((1/a[i][i],),)
    else:
        i,j = pivot
        delta = a[i][i]*a[j][j] - a[i][j]**2
        assert valuation(delta, p) == 2*b
        inverse = ((a[j][j]/delta, -a[i][j]/delta), (-a[i][j]/delta, a[i][i]/delta))
        if p == 2:
            stats["two by two at 2"] += 1
    rest = [i for i in range(m) if i not in pivot]
    schur = [
        [a[i][j] - sum(a[i][u]*inverse[g][h]*a[v][j]
                       for g,u in enumerate(pivot) for h,v in enumerate(pivot)) for j in rest]
        for i in rest
    ]
    return eliminate(schur,p,z,stats)


def check_matrix(a, stats):
    n = len(a)
    last = layers(a)
    for p,s in ((2,1),(2,2),(3,1),(5,1)):
        assert eliminate([[Fraction(x) for x in r] for r in a], p, s+1, stats) == last[p,s+1]
        stats["eliminations"] += 1
        if last[p,s+1]:
            stats["nonempty residual"] += 1
    for h in (1,2):
        m = n-h
        old = corner(a,range(m),range(m))
        if not det(old):
            continue
        first = layers(old)
        ordinary = layers(corner(a,range(m),range(m+h)))
        for p,s in ((2,1),(2,2),(3,1),(5,1)):
            # kappa is a local p^s times a unit. Present the intermediate
            # quotient using scaled columns and then discard the first s layers.
            current = old
            history = [first]
            for j in range(h):
                current = tuple(row+(p**s * a[i][m+j],) for i,row in enumerate(current))
                history.append(layers(current))
            depth = max((e for q,e in first.keys() | last.keys() if q == p), default=s)+2
            start = end = drops = 0
            for e in range(s+1, depth+1):
                t = e-s
                start += first[p,e]
                end += last[p,e]
                drops += first[p,e]-history[-1][p,e]
                for b,c in zip(history, history[1:]):
                    assert b[p,e]-c[p,e] in (0,1)
                    assert b[p,e] >= c[p,e] >= ordinary[p,e] >= last[p,e]-h
                assert end <= start+h*t-2*drops+2*h*s
                stats["shifted prefixes"] += 1
                if end > start+h*t-2*drops:
                    stats["need additive slack"] += 1
                if history[-1][p,e] > ordinary[p,e]:
                    stats["strict surjection"] += 1
                if drops:
                    stats["nonzero drop prefix"] += 1
                raw_loss = sum(first[p,j]-ordinary[p,j] for j in range(1,e+1))
                assert raw_loss >= drops
                if raw_loss > drops:
                    stats["strict comparison"] += 1


def check_quotients(stats):
    for r in range(1,5):
        for sizes in combinations_with_replacement(range(1,7),r):
            z = max(sizes)
            heights = [sum(e<=b for b in sizes) for e in range(1,z+1)]
            for mask in product((0,1), repeat=z):
                selected = [h for h,b in zip(heights, mask, strict=True) if b]
                lengths = [sum(mask[:b]) for b in sizes]
                for s in range(1,4):
                    actual = sum(max(0, r-s) for r in lengths)
                    assert actual == sum(selected[s:])
                    stats["quotient masks"] += 1
                    naive = sum(h*b for h,b in zip(heights[s:], mask[s:], strict=True))
                    if actual != naive:
                        stats["skipping by position fails"] += 1


def check_lower(stats):
    # Count nonsingular choices by brute force on a binary grid of free edges.
    for n in (3,4,5):
        pairs = list(combinations(range(n),2))
        for diag in product((-1,0,1),repeat=n):
            for letters in ((-1,1),(0,1),(1,3)):
                for root in (None, (0,1), (-1,1), (1,0), (1,1)):
                    size = n+int(root is not None)
                    a = [[0]*size for _ in range(size)]
                    for i,y in enumerate(diag):
                        a[i][i] = y
                    if root is not None:
                        c,b = root
                        a[n][n] = c
                        for i in range(n):
                            a[i][n] = a[n][i] = b
                    for vals in product(letters,repeat=len(pairs)):
                        for (i,j),x in zip(pairs,vals,strict=True):
                            a[i][j]=a[j][i]=x
                        if det(tuple(map(tuple,a))):
                            break
                    else:
                        raise AssertionError((diag,letters,root))
                    stats["diagonal grids"] += 1


def main():
    stats = Counter()
    for stream in (matrices(3,(-2,0,1)), matrices(3,(-3,0,3)), extra_matrices()):
        for a in stream:
            if det(a):
                check_matrix(a,stats)
    check_quotients(stats)
    check_lower(stats)
    assert stats["two by two at 2"] and stats["strict surjection"]
    assert stats["nonempty residual"] and stats["skipping by position fails"]
    print(dict(stats))


if __name__ == "__main__":
    main()
