"""Exact controls of protected pivots and the change of prefix weight."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from random import Random

from .layer_paths import matrices, corner, det
from .switching import rank


@lru_cache(maxsize=16384)
def words(a):
    d = rank(a,0)
    return sum(
        rank([(*row,x) for row,x in zip(a,v,strict=True)],0) == d
        for v in product((0,1),repeat=len(a))
    )


def extra(a):
    """Largest number of binary words after adding any one binary column."""
    return max(
        words(tuple((*row,x) for row,x in zip(a,v,strict=True)))
        for v in product((0,1),repeat=len(a))
    )


def inspect(a,n,stats):
    s = rank(a,0)
    if not 2 <= s < n or n-s>s:
        return
    bases = {
        i:abs(det(corner(a,i,i)))
        for i in combinations(range(n),s)
        if det(corner(a,i,i))
    }
    assert bases
    for old in bases:
        exterior = tuple(sorted(set(range(n))-set(old)))
        for r in range(min(s-len(exterior)+1,3)):
            for d in combinations(old,r):
                h = d+exterior
                if rank(corner(a,old,h),0) != len(h):
                    continue
                pivot = max((j for j in bases if set(h)<=set(j)),key=bases.get)
                assert not set(h)-set(pivot)
                stats["protected choices"] += 1
                # Cramer determinants, no floating point. Relative to the
                # best pivot containing H only its other slots can be tested.
                for y in set(range(n))-set(pivot):
                    for j,z in enumerate(pivot):
                        alt = pivot[:j]+(y,)+pivot[j+1:]
                        minor = det(corner(a,pivot,alt))
                        assert minor**2 == bases[pivot]*abs(det(corner(a,alt,alt)))
                        if z not in h:
                            assert abs(minor) <= bases[pivot]
                        elif abs(minor) > bases[pivot]:
                            stats["large protected coordinates"] += 1
                t = max(1,2*s//5)
                # Include one longer prefix to exercise a larger projected space.
                for length in {t,min(t+1,s-len(d))}:
                    for f in combinations(sorted(set(old)-set(d)),length):
                        stay = tuple(j for j in f if j in pivot)
                        assert not set(stay).intersection(h)
                        g = corner(a,f,h)
                        v = corner(a,stay,h)
                        u,up = len(h)-rank(g,0),len(h)-rank(v,0)
                        b = max(words(corner(a,f,h+(i,))) for i in old)
                        assert 2**(u+1)*b <= 2**(up+2)*extra(v)
                        stats["prefixes"] += 1
                        if len(stay) < len(f):
                            stats["shortened"] += 1
                        if up > u:
                            stats["increased nullity"] += 1


def main():
    stats = Counter()
    for a in matrices(4,(0,1)):
        inspect(a,4,stats)
    rng = Random(430)
    for n in (5,6):
        for _ in range(70):
            a = [[0]*n for _ in range(n)]
            for i in range(n):
                for j in range(i+1):
                    a[i][j] = a[j][i] = rng.randrange(2)
            inspect(tuple(map(tuple,a)),n,stats)
    # A prescribed basis does not give Cramer's inequality on protected slots.
    # With the extra word (0,1,1), the coordinates are (1,1,-2).
    b = ((1,1,1),(1,0,0),(0,1,0))
    block = tuple((0,0,0,*r) for r in b)+tuple((*r,0,0,0) for r in zip(*b))
    for y in product((0,1),repeat=3):
        v = (*y,0,0,0)
        a = tuple((*r,x) for r,x in zip(block,v,strict=True))+((*v,0),)
        inspect(a,7,stats)
    print(dict(stats))
    assert stats["large protected coordinates"] and stats["increased nullity"]


if __name__ == "__main__":
    main()
