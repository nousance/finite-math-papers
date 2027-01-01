"""Exact checks of the prescribed-column rank argument and prime selection."""
from collections import Counter
from itertools import combinations, product
from random import Random

from .layer_paths import corner, det, factors, matrices
from .switching import rank

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def columns(n, indices, rng):
    """A basis for F with identity rows at P, in the original coordinates."""
    j = {v:i for i,v in enumerate(indices)}
    return [[int(j[i] == k) if i in j else rng.randrange(-2,3)
             for k in range(len(indices))] for i in range(n)]


def compare(n, rng, stats):
    order = list(range(n))
    rng.shuffle(order)
    p = rng.randrange(2,n//2+1)
    P, outside = order[:p], order[p:]
    K = set(P[:rng.randrange(p+1)])
    if rng.randrange(2):
        K.add(outside[0])
    R = [v for v in outside if v not in K]
    F = columns(n, P, rng)
    # D never meets K, but may include pivots. Keep |I| large enough.
    available = [v for v in P if v not in K]
    count = rng.randrange(min(len(R)//2, len(available))+1)
    A = R[:count]
    D = set(A) | set(available[count:count+rng.randrange(len(available)-count+1)])
    L = [v for v in P if v not in D | K][:count]
    assert len(L) == len(A)
    s = len(R)//2
    I1, I2 = R[count:count+s], R[count+s:]
    J = I1+I2+L
    assert len(J) == len(R) and not (set(J) & (D | K))
    H = [[0]*n for _ in range(n)]
    edges = set()
    for rows, cols in [(I1,I2), (I1,L), (A,I1)]:
        for i,j in product(rows, cols):
            key = frozenset((i,j))
            assert key not in edges and len(key) == 2 and not key & K
            edges.add(key)
            H[i][j] = H[j][i] = rng.choice((-1,0,0,0,0,0,0,1))
    # Form the full augmented matrix, then eliminate its pivot block.
    mat = [F[i]+[H[i][j] for j in J] for i in range(n)]
    eliminated = {
        i: [H[i][j]-sum(x*H[t][j] for t,x in zip(P,F[i],strict=True)) for j in J]
        for i in R
    }
    # Compute Q2 in a separate order from its two claimed off-diagonal blocks.
    top = [[H[i][j] for j in I2+L] for i in I1]
    bottom = [[H[i][j]-sum(F[i][P.index(t)]*H[j][t] for t in L) for j in I1]
              for i in I2+A]
    assert [eliminated[i][s:] for i in I1] == top
    assert [eliminated[i] for i in I2+A] == [row+[0]*(len(R)-s) for row in bottom]
    assert rank(mat,0) >= len(P)+rank(top,0)+rank(bottom,0)
    stats["quotient comparisons"] += 1
    stats["two different sides"] += int(bool(A))
    stats["nonzero transpose correction"] += int(
        bottom != [[H[i][j] for j in I1] for i in I2+A]
    )
    stats["K outside pivots"] += len(K - set(P))


def nondecreases(a, p, stats):
    """Condition on every possible prefix and test both choices of the diagonal."""
    order = len(a)
    r = rank(a,p)
    successes = 0
    for v in product((0,1), repeat=order):
        block = tuple(row+(x,) for row,x in zip(a,v,strict=True))
        inside = rank(block,p) == r
        for c in (0,1):
            new = rank(block+(v+(c,),),p)
            assert 0 <= new-r <= 2
            assert (new-r <= 1) == inside
            stats["extensions"] += 1
        successes += int(inside)
    assert successes <= 2**r
    stats["prefixes with positive loss"] += int(r < order)


def primes_at_last_visit(a, stats):
    """For each witnessed high corank check the candidate prime at the last visit."""
    n = len(a)
    prefixes = [corner(a,range(i),range(i)) for i in range(n+1)]
    ordinary = [i-rank(prefix,0) for i,prefix in enumerate(prefixes)]
    for p in (2,3,5,7):
        losses = [i-rank(prefix,p) for i,prefix in enumerate(prefixes)]
        for J in range(2,losses[-1]+1):
            H = J//2
            if max(ordinary) >= H:
                stats["real exception"] += 1
                continue
            i = max(t for t,d in enumerate(losses) if d == H)
            assert min(losses[i:]) == H
            assert 2*sum(y>=x for x,y in zip(losses[i:-1], losses[i+1:],strict=True)) >= n-i
            # The choice of a minor is made without using the value of p.
            k = i-H+1
            ds = (det(corner(prefixes[i],u,v)) for u in combinations(range(i),k)
                  for v in combinations(range(i),k))
            minor = next(d for d in ds if d)
            assert p in factors(abs(minor))
            stats["prime witnesses"] += 1


def main():
    rng = Random(46903)
    stats = Counter()
    for n in range(5,15):
        for _ in range(120):
            compare(n,rng,stats)
    for n in range(1,5):
        for a in matrices(n,(0,1)):
            for p in (2,3,5):
                nondecreases(a,p,stats)
            primes_at_last_visit(a,stats)
    # The 3x3 binary block has every leading minor nonzero over the reals
    # and determinant -2. Its direct sums give nonvacuous last visits.
    block = ((1,1,0),(1,0,1),(0,1,1))
    assert det(block) == -2
    for count in range(2,6):
        indices = range(3*count)
        a = tuple(tuple(block[i%3][j%3] if i//3 == j//3 else 0 for j in indices)
                  for i in indices)
        primes_at_last_visit(a,stats)
    assert stats["prime witnesses"] and stats["nonzero transpose correction"]
    print(dict(stats))


if __name__ == "__main__":
    main()
