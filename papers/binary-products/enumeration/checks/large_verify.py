"""Enumerate all large sign domains without an input shape list or coefficient table.

Python 3.10+, standard library only. This side of the comparison reads no files.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations_with_replacement, permutations, product
from math import comb, factorial, gcd
from pathlib import Path
from typing import NamedTuple


class Test(NamedTuple):
    denominator: int
    row: tuple
    mask: int


class State(NamedTuple):
    forms: tuple
    mask: int


def signed_sums(weights):
    out = [0]
    for w in weights:
        out = [x - w for x in out] + [x + w for x in out]
    return out


def mask(weights, target):
    # One representative per antipodal pair, with last coordinate positive.
    last = weights[-1]
    return sum(1 << k for k, v in enumerate(signed_sums(weights[:-1])) if abs(last+v) == target)


def absolute_tests(r, least):
    """Adjacent good residual assignments force a small alphabet and a rational parameter."""
    seen = set()
    for s in range(2, r+1):
        seen.add((1, (0,)*(r-s) + (1,)*s))
    for p in range(1, r+1):
        for d in range(1, r+1):
            if d == p or gcd(p, d) != 1:
                continue
            alphabet = sorted({0, d, p, abs(d-p), d+p})
            for multiset in combinations_with_replacement(alphabet, r-1):
                if multiset[-1] == 0:
                    continue
                seen.add((d, tuple(sorted((*multiset, p)))))
    for d, row in sorted(seen):
        if mask(row, d).bit_count() >= least:
            yield d, row


def assignments(row):
    # Distinct permutations, then all relative signs.
    m = len(row)
    freq = Counter(row)
    keys = sorted(freq)
    current = [0]*m

    def visit(k, started):
        if k == m:
            yield tuple(current)
            return
        for v in keys:
            if not freq[v]:
                continue
            freq[v] -= 1
            current[k] = v
            yield from visit(k+1, started or v != 0)
            if started and v:
                current[k] = -v
                yield from visit(k+1, True)
            freq[v] += 1

    yield from visit(0, False)


def zero_sets(r, least):
    # A hyperplane with density >1/4 has equal nonzero absolute coefficients.
    for s in range(2,r+1,2):
        if comb(s, s//2)*2**(r-s) >= 2*least:
            for row in assignments((0,)*(r-s)+(1,)*s):
                yield mask(row, 0)


def spanning(region, n, zero):
    return 2*region.bit_count() > n or all(region & ~z for z in zero)


def all_tests(r, least, n, zero):
    tests = []
    for den, row in absolute_tests(r, least):
        if spanning(mask(row,den), n, zero):
            tests.extend(Test(den, v, mask(v,den)) for v in assignments(row))
    return tests


def star(forms):
    """Classify a generated family only when reporting the results."""
    if len(forms) < 2:
        return False
    pairs = []
    for f in forms:
        indices = {j for j,x in enumerate(f.row) if x}
        if len(indices)!=3 or f.denominator!=1 or max(map(abs, f.row))!=1:
            return False
        pairs.append(indices)
    core = set.intersection(*pairs)
    if len(core)!=2 or len(set.union(*pairs))!=len(forms)+2:
        return False
    i, j = core
    return len({f.row[i]*f.row[j] for f in forms})==1


def shape(test):
    return test.denominator, tuple(sorted(map(abs, test.row)))


def key(forms):
    """Canonicalize extra forms under independent sign changes and permutations of both sides."""
    if not forms:
        return ("empty",)
    if len(forms)==1:
        return ("one",shape(forms[0]))
    groups = defaultdict(list)
    for f in forms:
        groups[shape(f)].append(f.row)
    labels = tuple(sorted(groups))
    # Each orientation of a test can be reversed. A simultaneous reversal has no effect.
    best = None
    for ordered in product(*(permutations(groups[k]) for k in labels)):
        rows = tuple(x for parts in ordered for x in parts)
        # If a column is nonzero in all rows, normalize its entries to be positive.
        # Every possible choice of such a column is tried, so this condition is invariant.
        anchors = {tuple(1 if x*col[0]>0 else -1 for x in col[1:])
                   for col in zip(*rows) if all(col)}
        for signs in anchors or product((1, -1), repeat=len(rows)-1):
            signed = [rows[0], *(tuple(e*x for x in v) for e,v in zip(signs,rows[1:]))]
            cols = tuple(sorted(min(col,tuple(-x for x in col)) for col in zip(*signed)))
            if best is None or cols < best:
                best = cols
    return ("general",tuple(sorted(map(shape,forms))),best)


def catalogue(r, least, n, zero):
    """Generate the complete orbit graph by extending a family of tests by one member."""
    tests = all_tests(r,least,n,zero)
    assert len(set(t[:2] for t in tests))==len(tests)
    base = State((), (1 << n)-1)
    states = [base]
    weight = [1]
    index = {key(()):0}
    parents = defaultdict(Counter)
    for i, (forms,region) in enumerate(states):
        # All incoming edges are processed before their common child.
        if i:
            mult = sum(weight[p]*c for p,c in parents[i].items())
            count, rem = divmod(mult,len(forms))
            assert not rem and count > 0
            weight.append(count)
        for test in tests:
            d = region & test.mask
            if d.bit_count()<least or not spanning(d,n,zero) or test in forms:
                continue
            candidate = forms+(test,)
            name = key(candidate)
            if name not in index:
                index[name] = len(states)
                states.append(State(candidate,d))
            j = index[name]
            assert j>i and states[j].mask.bit_count()==d.bit_count()
            parents[j][i] += 1
    assert len(tests)==sum(w for s,w in zip(states,weight) if len(s.forms)==1)
    print("rank",r,"tests",len(tests),"states",len(states),"labelled families",sum(weight),flush=True)
    return states, weight, parents


def pivot_lists(r, forms):
    """Count distinct ordered columns whose greedy independent columns are the axes."""
    active = [sum(1 << j for j,v in enumerate(f.row) if v) for f in forms]
    lists = []
    for chosen in range(1 << r):
        avail = sum(not (a & ~chosen) for a in active)
        row = [int(chosen==0)] + [0]*avail
        for j in range(r):
            if chosen>>j & 1:
                for k, count in enumerate(lists[chosen^(1 << j)]):
                    row[k] += count
        for k in range(1,avail+1):
            row[k] += (avail-k+1)*row[k-1]
        lists.append(row)
    assert lists[-1][0] == factorial(r)
    return lists[-1]


def count_sets(r, least, n, zero, states, weight, parents):
    """Recover counts for each exact family by removing its strict extensions."""
    # below[j][i] is the number of i-subfamilies inside one representative of j.
    below = []
    for j,s in enumerate(states):
        sub = Counter()
        for i,c in parents[j].items():
            drops, rem = divmod(weight[i]*c,weight[j])
            assert rem==0 and drops>0
            for k,w in below[i].items():
                sub[k] += drops*w
        for k in sub:
            sub[k], rem = divmod(sub[k], len(s.forms)-len(states[k].forms))
            assert rem==0
        sub[j] = 1
        assert sum(sub.values()) == 2**len(s.forms)
        below.append(sub)

    total = defaultdict(Counter)
    actual = {}
    for j in reversed(range(len(states))):
        region = states[j].mask
        size = region.bit_count()
        # Two different hyperplanes share at most 1/4 of the projective sign cube.
        overlap = Counter((region & z).bit_count() for z in zero)
        by_size = Counter()
        for a in range(least,size+1):
            spanning_count = comb(size,a)-sum(h*comb(v,a) for v,h in overlap.items() if v>=a)
            val = weight[j]*spanning_count-total[j][a]
            assert val>=0 and val%weight[j]==0
            if val:
                by_size[a]=val
        for i,m in below[j].items():
            if i==j:
                continue
            for a,v in by_size.items():
                total[i][a] += v*m
        actual[j]=by_size

    answer = Counter()
    for j,s in enumerate(states):
        q = r+len(s.forms)
        for u,lists in enumerate(pivot_lists(r,s.forms)):
            for a,m in actual[j].items():
                answer[a,r+u,q] += lists*m
    for (a,b,q), val in answer.items():
        answer[a,b,q], rem = divmod(val*factorial(a), n*factorial(r))
        assert rem==0 and answer[a,b,q]>0
        assert answer[a,b,q]%factorial(b-1)==0
        assert answer[a,b,q]%factorial(a-1)==0
    return answer


def report(r, fraction, out):
    n=1 << (r-1)
    least=(n*fraction.numerator+fraction.denominator-1)//fraction.denominator
    assert least*4>n
    zero=tuple(zero_sets(r,least))
    assert len(set(zero))==len(zero)
    states,weight,parents=catalogue(r,least,n,zero)
    answer=count_sets(r,least,n,zero,states,weight,parents)
    lines=[]
    for s,w in zip(states,weight):
        active=sum(any(col) for col in zip(*(f.row for f in s.forms)))
        lines.append(f"{active} {len(s.forms)} {s.mask.bit_count()} {int(star(s.forms))} {w} "
                     + " ".join(f'{f.denominator}/'+','.join(map(str,f.row)) for f in s.forms))
    (out/f"orbits{r}.txt").write_text("".join(s.rstrip()+"\n" for s in lines))
    (out/f"direct{r}.txt").write_text("".join("%d %d %d %d\n" % (*k,v) for k,v in sorted(answer.items())))
    print("minimum", least, "cells",len(answer),"q",max(q for a,b,q in answer),flush=True)
    return answer


def main():
    ap=ArgumentParser(description=__doc__)
    ap.add_argument("dest",type=Path)
    ap.add_argument("ranks",type=int,nargs="+")
    ap.add_argument("--cut",type=Fraction,default=Fraction(7,16))
    args=ap.parse_args()
    if not __debug__ or not Fraction(1,4)<args.cut<=1 or min(args.ranks)<2:
        raise SystemExit("Use assertions, cutoff in (1/4,1] and rank at least two.")
    args.dest.mkdir(parents=True,exist_ok=True)
    for r in args.ranks:
        report(r,args.cut,args.dest)


if __name__ == "__main__":
    main()
