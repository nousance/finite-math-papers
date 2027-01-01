"""Direct small checks of the two widths and the moving interval of layers."""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from math import gcd
from random import Random

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


@lru_cache(maxsize=8192)
def det(a):
    """Expand a small determinant by the first row."""
    if not a:
        return 1
    return sum(
        (-1)**j * u * det(tuple(r[:j]+r[j+1:] for r in a[1:]))
        for j, u in enumerate(a[0]) if u
    )


def corner(b, rows, cols):
    return tuple(tuple(b[i][j] for j in cols) for i in rows)


def factors(n):
    assert n > 0
    ans = Counter()
    p = 2
    while p*p <= n:
        while not n % p:
            ans[p] += 1
            n //= p
        p += 1
    if n > 1:
        ans[n] += 1
    return ans


@lru_cache(maxsize=4096)
def layers(a):
    """Compute heights from determinantal divisors for a full-row-rank presentation."""
    m = len(a)
    h = len(a[0]) if a else 0
    assert m <= h
    previous = previous_factor = 1
    k = Counter()
    for j in range(1,m+1):
        divisor = 0
        for rows in combinations(range(m),j):
            for cols in combinations(range(h),j):
                divisor = gcd(divisor,det(corner(a,rows,cols)))
                if divisor == previous:
                    break
            if divisor == previous:
                break
        assert divisor and not divisor % previous
        f = divisor // previous
        assert not f % previous_factor
        previous,previous_factor = divisor,f
        for p,e in factors(f).items():
            for i in range(1,e+1):
                k[p,i] += 1
    return k


def matrices(n, alphabet):
    indices = list(combinations(range(n),2)) + [(i,i) for i in range(n)]
    for word in product(alphabet, repeat=len(indices)):
        a = [[0]*n for _ in range(n)]
        for (i,j), v in zip(indices,word,strict=True):
            a[i][j]=a[j][i]=v
        yield tuple(map(tuple,a))


def check_extension(b,h):
    m = len(b)-h
    history = [layers(corner(b,range(m),range(m+i))) for i in range(h+1)]
    first,common,last = history[0],history[-1],layers(b)
    stats = Counter({f"width {h}":1})
    for p in {p for p,_ in first.keys() | last.keys()} | {2}:
        emax = max([e for a,e in first.keys() | last.keys() if a==p],default=0)+1
        seq = [(p,e) for e in range(1,emax+1)]
        for pe in seq:
            assert 0 <= last[pe]-common[pe] <= h
            for old,new in zip(history,history[1:]):
                assert old[pe]-new[pe] in (0,1)
                assert old[pe]+h >= last[pe]
        for t in range(emax+1):
            v = seq[:t]
            Fc,Fb,Fq = [sum(k[pe] for pe in v) for k in (first,last,common)]
            assert Fb <= Fc+h*t-2*(Fc-Fq)
            stats["prefixes"] += 1
        for d in (1,2,3,5):
            for u in range(5):
                def power(depth,group):
                    return sum(
                        max(0,group[pe]-j) for pe in seq
                        for j in range(2+depth,2+depth+2*d)
                    )
                before = power(u+h,first)
                after = power(u,last)
                bill = sum(
                    2*min(2*d,max(0,old[pe]-u))
                    for old,new in zip(history,history[1:])
                    for pe in seq if old[pe] == new[pe]
                )
                assert after <= before + bill
                if after > before:
                    stats["positive increase"] += 1
                stats["intervals"] += 1
    return stats


def extra_matrices():
    rng = Random(37)
    for i in range(328):
        n = 3+i%4
        scale = rng.choice([2,3,4,8,9,12,25])
        limit = rng.randint(n-2,n)
        a = [[0]*n for _ in range(n)]
        for u in range(n):
            for v in range(u+1):
                a[u][v]=a[v][u]=rng.randint(-2,2)*(scale if u<limit else 1)
        yield tuple(map(tuple,a))


def main():
    stats = Counter()
    for stream in (matrices(4, (0,1)), matrices(3, (-1,0,1)), extra_matrices()):
        for b in stream:
            if not det(b):
                continue
            for h in (1,2):
                n = len(b)-h
                if det(corner(b,range(n),range(n))):
                    stats.update(check_extension(b,h))
    assert stats["positive increase"] > 50 and stats["width 1"] and stats["width 2"]
    print(dict(stats))


if __name__ == "__main__":
    main()
