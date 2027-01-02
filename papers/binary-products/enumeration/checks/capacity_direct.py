"""Independent reconstruction of the boundary weights without the small-rank tables."""
from collections import Counter
from fractions import Fraction as Q
from functools import cache
from itertools import combinations
from math import comb
from pathlib import Path
from runpy import run_path
import sys

HERE = Path(__file__).resolve().parent
cap = run_path(str(HERE/"capacity.py"))
domain = run_path(str(HERE/"half_audit.py"))
rank = domain["rank"]


def dual_columns(forms):
    """Columns of a matrix of fundamental relations, with signs and order removed."""
    k = len(forms)
    values = [tuple(int(i==j) for j in range(k)) for i in range(k)]
    for col in zip(*forms):
        if any(col):
            values.append(min(col,tuple(-x for x in col)))
    return tuple(sorted(values))


@cache
def normalized(data):
    """A spanning subset omits an independent set in the dual matroid."""
    k = len(data[0]) if data else 0
    poly = [sum(rank(sub)==s for sub in combinations(data,s)) for s in range(k,-1,-1)]
    return tuple(Q(c,poly[0]) for c in poly)


def primitive(n):
    points = domain["signs"](n)
    cover, copies = domain["test_masks"](n,points)
    limit = len(points)
    least = (limit*15+31)//32
    full = (1 << limit)-1
    regions = {full}
    for mask in sorted(set(cover)-copies):
        regions.update({s & mask for s in regions if (s & mask).bit_count() >= least})
    mult = Counter()
    hist = Counter()
    for target in sorted(regions):
        if target.bit_count() > limit//2 or rank(points[i] for i in domain["indices"](target))!=n:
            continue
        options = [(mask,v) for mask in cover if target & mask==target for v in cover[mask]]
        for k in range(1,len(options)+1):
            for family in combinations(options,k):
                common = full
                for mask,_ in family:
                    common &= mask
                forms = [v for _,v in family]
                if common!=target or not all(any(col) for col in zip(*forms)):
                    continue
                rho = Q(target.bit_count(),limit)
                assert rho in (cap["CUT"],cap["HALF"])
                hist[rho,k] += 1
                for t in range(k+1):
                    for subset in combinations(forms,t):
                        mult[rho,dual_columns(subset)] += (-1)**(k-t)
    print("Active axes",n,"families by size of test list",
          sorted((str(p),k,w) for (p,k),w in hist.items()))
    out = Counter()
    for (rho,data),count in mult.items():
        p = normalized(data)
        for u,w in enumerate(p):
            out[rho,len(p)-1,u] += count*w
    return cap["clean"](out)


def special():
    for blocks,expected in [
        (("123","145"),(15,7,1)),
        (("123","12345"),(15,7,1)),
        (("123","456"),(16,8,1)),
        (("12345","167"),(23,9,1)),
        (("123","1234567"),(23,9,1)),
        (("12345","1234567"),(23,9,1)),
        (("123","124","567"),(48,36,10,1)),
        (("123","45678"),(24,10,1)),
        (("123456789",),(10,1)),
    ]:
        r = len(set("".join(blocks)))
        forms = [tuple(int(str(i+1) in block) for i in range(r)) for block in blocks]
        accepted = [x for x in domain["signs"](r)
                    if all(abs(sum(y*z for y,z in zip(x,f)))==1 for f in forms)]
        assert rank(accepted)==r
        rho = Q(len(accepted),2**(r-1))
        assert rho == (Q(9,16) if r<=6 else Q(63,128) if r==9 else Q(15,32))
        for t in range(len(blocks)+1):
            for ids in combinations(range(len(blocks)),t):
                p = cap["profile"](tuple(blocks[i] for i in ids))
                assert normalized(dual_columns(tuple(forms[i] for i in ids))) == tuple(Q(c,p[0]) for c in p)
        assert cap["profile"](blocks)==expected
    print("All displayed pairs and the six larger systems have the expected dual spanning counts.")


def main(directory):
    special()
    constants = {k:primitive(k) for k in range(4,7)}
    assert constants==cap["residuals"](directory)
    print("The",sum(map(len,constants.values())),"nonzero boundary coefficients agree without a seed table.")
    for r in range(2,8):
        table = cap["read"](directory,r)
        complete = cap["weights"](r,constants)
        assert complete==cap["invert"](table,r)
        by_x = Counter()
        for (rho,t,u),v in complete.items():
            if u == 0:
                by_x[rho] += v
        # All spanning a-sets, usually called the trivial b=r column count.
        assert cap["clean"](by_x)=={Q(1):1,Q(1,2):-r*(r-1)}
    print("Capacity weights and the count for a basis of observed columns agree at ranks 2..7.")


if __name__ == "__main__":
    if not __debug__ or len(sys.argv)!=2:
        raise SystemExit("Run with assertions enabled and supply the next.sh build directory")
    main(Path(sys.argv[1]))
