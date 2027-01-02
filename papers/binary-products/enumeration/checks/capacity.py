"""Reconstruct the large-row counts by observed size AND available capacity.

Run with the growth directory produced by next.sh. Recovery uses only r=4,5,6.
The independent r=7 table is consulted after constructing the weights.
"""
from collections import Counter, defaultdict
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from math import comb, factorial
from pathlib import Path
import sys


HALF = Q(1, 2)
CUT = Q(15, 32)


def clean(d):
    return {k:v for k,v in d.items() if v}


def add(result, weight, factor=1):
    for key,value in weight.items():
        result[key] += factor*value


def rank(rows):
    pivots = {}
    for w in rows:
        for j in range(len(w)):
            x = w[j]
            if not x:
                continue
            if j not in pivots:
                pivots[j] = w
                break
            u = pivots[j]
            w = [a*u[j]-b*x for a,b in zip(w,u)]
    return len(pivots)


@cache
def profile(blocks):
    """Spanning polynomial of the axes plus the indicated positive tests."""
    axes = sorted(set("".join(blocks)))
    forms = [tuple(int(i == j) for i in axes) for j in axes]
    forms += [tuple(int(i in block) for i in axes) for block in blocks]
    k = len(axes)
    return tuple(sum(rank(rows) == k for rows in combinations(forms, k+l)) for l in range(len(blocks)+1))


@cache
def difference(blocks):
    """Boolean difference of the normalized spanning polynomial, retaining the capacity."""
    result = Counter()
    for t in range(len(blocks)+1):
        for sub in combinations(blocks, t):
            p = profile(sub)
            assert p[0] and p[-1]==1
            for u, number in enumerate(p):
                result[t,u] += (-1)**(len(blocks)-t)*Q(number,p[0])
    return clean(result)


@cache
def known(r):
    """Keys are density, available excess, observed excess."""
    answer = Counter()
    n = 2**(r-1)
    answer[Q(1), 0, 0] = Q(1)
    answer[HALF, 0, 0] = -Q(r*(r-1))

    def family(rho, blocks, multiplicity, h=0):
        if multiplicity:
            assert (rho*n).denominator == 1
            for (t,u),value in difference(blocks).items():
                answer[rho,t,u] += multiplicity*value
                if h:
                    answer[HALF,t,u] -= h*multiplicity*value

    # Families above half, including the three non-star pairs.
    for s in (3,5,7):
        family(Q(comb(s, s//2),2**(s-1)), ("1234567"[:s],), 2**(s-1)*comb(r,s), 3 if s==3 else 0)
    family(Q(9,16), ("123","456"), 160*comb(r,6))
    family(Q(9,16), ("123","145"), 240*comb(r,5))
    family(Q(9,16), ("123","12345"), 160*comb(r,5))
    for k in range(2,r-1):
        rho = HALF+Q(1, 2**(k+1))
        mult = 2**(k+1)*comb(r,2)*comb(r-2,k)
        for t in range(k+1):
            factor = mult*(-1)**(k-t)*comb(k,t)
            for u in range(t+1):
                value = Q(factor*comb(t,u), (u+1)*2**u)
                answer[rho,t,u] += value
                answer[HALF,t,u] -= value

    # The six additional large-support families on 7 to 9 coordinates.
    for blocks, count in (
        (("12345","167"),6720),
        (("123","1234567"),2240),
        (("12345","1234567"),1344),
        (("123","124","567"),6720),
    ):
        family(CUT, blocks, count*comb(r,7))
    family(CUT, ("123","45678"), 3584*comb(r,8))
    family(Q(63,128), ("123456789",), 256*comb(r,9))
    return clean(answer)


def read(d, r):
    path = d/f"joint{r}.txt"
    table = {}
    for line in path.read_text().splitlines():
        a,b,q,j = map(int,line.split())
        assert r<=b<=q and a>=r and j>0 and (a,b,q) not in table
        table[a,b,q] = j
    return table


def invert(table, r):
    n = 2**(r-1)
    least = (15*n+31)//32
    result = Counter()
    for (a,b,q), j in table.items():
        if a < least:
            continue
        value = Q(n*factorial(r)*j, factorial(a)*factorial(b))
        for x in range(least,a+1):
            result[Q(x,n),q-r,b-r] += (-1)**(a-x)*comb(a,x)*value
    return clean(result)


def residuals(d):
    result = {}
    for r in range(4,7):
        row = Counter(invert(read(d,r),r))
        add(row, known(r), -1)
        for k,data in result.items():
            add(row,data,-comb(r,k))
        result[r] = clean(row)
        assert all(rho in (CUT,HALF) for rho,_,_ in result[r])
    return result


def weights(r, residual):
    assert r>=2
    answer = Counter(known(r))
    for k,data in residual.items():
        add(answer,data,comb(r,k))
    return clean(answer)


def census(r, poly):
    """Invert the weights for every qualifying number of observed rows."""
    n = 2**(r-1)
    least = (15*n+31)//32
    result = Counter()
    for (rho,t,u), v in poly.items():
        assert (rho*n).denominator == 1 and 0<=u<=t
        x = int(rho*n)
        factor = v*factorial(r+u)/(n*factorial(r))
        for a in range(least,x+1):
            result[a,r+u,r+t] += factor*factorial(a)*comb(x,a)
    assert all(v>=0 and v.denominator==1 and (not v or a>=r) for (a,b,q),v in result.items())
    return clean(result)


def whitney(r, poly):
    """At each density, resonance and rescaled threshold, both kinds. Keep the excess."""
    result = defaultdict(Counter)
    for (rho,t,u),value in poly.items():
        factor = value*rho/factorial(r)
        result[rho,t]["resonance first"] += factor*(r+u)*(-1)**u
        result[rho,t]["threshold first"] += factor*(-1)**u
        if t == u:
            result[rho,t]["resonance second"] += factor*(r+t)
            result[rho,t]["threshold second"] += factor
    return result


def large_excess(r, a, t):
    """Number of projective row sets with exactly t>=5 extra compatible forms."""
    assert 5 <= t <= r-2
    h = 2**(r-2)
    return 2**(t+1)*comb(r,2)*comb(r-2,t)*sum(
        (-2)**k * comb(r-2-t,k) * (comb(h+(h >> (t+k)),a)-comb(h,a))
        for k in range(r-t-1)
    )


def test_large_excess(r, poly):
    n = 2**(r-1)
    least = (15*n+31)//32
    by_t = defaultdict(list)
    for (rho,t,u),v in poly.items():
        if t>=5:
            by_t[t,u].append((int(rho*n),v))
    for t in range(5,r-1):
        for u in range(t+1):
            for a in range(least, n+1):
                value = large_excess(r,a,t)*Q(comb(t,u),(u+1)*2**u)
                assert value==sum(v*comb(x,a) for x,v in by_t[t,u])


def main(directory):
    seed = residuals(directory)
    for k,block in seed.items():
        print("Active support", k, "boundary coefficients", len(block))
        for (rho,t,u),v in sorted(block.items(), reverse=True):
            print(rho,t,u,v)
    for r in range(2,10):
        poly = weights(r,seed)
        test_large_excess(r,poly)
        actual = census(r,poly)
        if r<=7:
            table = read(directory,r)
            expected = {k:j for k,j in table.items() if k[0]*32>=15*2**(r-1)}
            assert actual == expected
            assert invert(table,r) == poly
        print("Real rank of signs",r,"large-row capacity entries",len(actual),
              "largest capacity",max(q for a,b,q in actual))
        assert len(actual)==[1,3,14,41,87,183,387,826][r-2]
        assert max(q for a,b,q in actual)==[2,4,8,9,10,12,14,16][r-2]
        if r==7:
            power = {int(x): (Q(y),Q(z)) for x,y,z in
                     (line.split() for line in Path(__file__).with_name("next_powers.txt").read_text().splitlines())}
            power_values = whitney(r,poly)
            for x in range(30,65):
                for i,name in enumerate(("resonance first","resonance second")):
                    assert sum(v[name] for (rho,t),v in power_values.items() if rho*64==x)==power.get(x,(0,0))[i]
    print("All qualifying cells through sign matrix rank seven agree. Rank seven was held out.")


if __name__ == "__main__":
    if not __debug__ or len(sys.argv)!=2:
        raise SystemExit("Use Python with assertions enabled and supply the next.sh build directory")
    main(Path(sys.argv[1]))
