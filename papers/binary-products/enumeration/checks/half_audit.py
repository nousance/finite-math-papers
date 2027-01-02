"""Independent projective-domain enumeration down to and including mass 15/32.

Run with python3 -IBS -Werror checks/half_audit.py from the enumeration directory.
No census or precomputed matroid table is used to generate the domains.
See arguments/WhitneyHalfAudit.md for completeness of the test list at equality.
"""
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import combinations, product
from math import comb, factorial
from pathlib import Path

ETA = F(15, 32)


def indices(mask):
    while mask:
        b = mask & -mask
        yield b.bit_length()-1
        mask ^= b


def signs(r):
    return [tuple([1] + [1-2*((i >> k) & 1) for k in range(r-1)])
            for i in range(2**(r-1))]


def signed(c):
    """Choose the positive first nonzero coefficient within each pair."""
    return product([1], *[(1, -1) for _ in range(c-1)])


def candidates(r):
    """Return (coefficients, target absolute value), scaling halves by two."""
    for length in range(2, r+1):
        for support in combinations(range(r), length):
            for orientations in signed(length):
                v = [0]*r
                for i, a in zip(support, orientations):
                    v[i] = a
                if length == 2:
                    yield tuple(v), 0
                if length in (3, 5, 7, 9):
                    yield tuple(v), 1
                if length in (4, 6):
                    yield tuple(v), 2
                    for i in support:
                        v[i] *= 2
                        yield tuple(v), 1
                        v[i] //= 2


def rank(vectors):
    pivots = {}
    for v in vectors:
        for j in range(len(v)):
            if not v[j]:
                continue
            if j not in pivots:
                pivots[j] = v
                break
            p = pivots[j]
            v = [p[j]*a-v[j]*b for a, b in zip(v, p)]
    return len(pivots)


def test_masks(r, rows):
    cover = defaultdict(list)
    copies = set()
    for v, target in candidates(r):
        H = sum(1 << j for j, x in enumerate(rows) if abs(sum(a*b for a, b in zip(x, v))) == target)
        assert H.bit_count() >= ETA*len(rows)
        if target == 0:
            copies.add(H)
            cover[H] = []
        else:
            cover[H].append(v)
    assert len(copies) == r*(r-1)
    assert all(not cover[H] for H in copies)
    return cover, copies


def shifts(r):
    """Bit permutations for the signed coordinate group on projective rows."""
    def low(block):
        return sum(1 << j for j in range(2**(r-1)) if block(j))

    toggle = [(1, low(lambda j: j & 1 == 0))]
    # Swap successive coordinates 1,...,r-1 and flip coordinate 1.
    toggle.extend((1 << i, low(lambda j: (j >> i) & 3 == 1)) for i in range(r-2))
    # Swapping 0 with 1 reorients the rows with negative first varying bit.
    pivot = [(1 << i, low(lambda j: j & 1 and not ((j >> i) & 1))) for i in range(1, r-1)]
    return toggle, pivot


def swap(H, stride, source):
    b = (H ^ (H >> stride)) & source
    return H ^ b ^ (b << stride)


def lattice(r, rows, cover):
    """Intersect the complete list of generators modulo signed permutations."""
    full = (1 << len(rows)) - 1
    threshold = (15*len(rows) + 31)//32
    toggle, pivot = shifts(r)
    rep = {full: full}
    sizes = {full: 1}
    queue = [full]
    for parent in queue:
        if parent.bit_count() == threshold:
            continue
        for generator in cover:
            H = parent & generator
            if H.bit_count() < threshold or H in rep:
                continue
            queue.append(H)
            old_size = len(rep)
            rep[H] = H
            stack = [H]
            while stack:
                S = stack.pop()
                for stride, source in toggle:
                    T = swap(S, stride, source)
                    if T not in rep:
                        rep[T] = H
                        stack.append(T)
                T = S
                for stride, source in pivot:
                    T = swap(T, stride, source)
                if T not in rep:
                    rep[T] = H
                    stack.append(T)
            sizes[H] = len(rep)-old_size
    assert sum(sizes.values()) == len(rep)
    return sizes, rep


def subspace_data(forms, r):
    """Directly sum all spanning subsets with each possible mark."""
    vectors = [tuple(int(i == j) for j in range(r)) for i in range(r)] + forms
    q = len(vectors)
    counts = [0]*(q-r+1)
    by_mark = [[0]*r for _ in range(q)]
    for t in range(1, q+1):
        weight = (-1)**(t-1)
        for A in combinations(range(q), t):
            k = rank(vectors[i] for i in A)
            if k == r:
                counts[t-r] += 1
            for i in A:
                by_mark[i][r-k] += weight
    mobius = sum(abs(poly[0]) for poly in by_mark)
    assert mobius == sum((-1)**i*(i+r)*c for i, c in enumerate(counts))
    return tuple(counts), [F(mobius, counts[0]), F(q, counts[0])], Counter(map(tuple, by_mark))


def active(r, H, rows):
    n = len(rows)
    flips = [n-1] + [1 << j for j in range(r-1)]
    return [i for i, flip in enumerate(flips) if any(not (H >> (j ^ flip)) & 1 for j in indices(H))]


def incidence(masks, n):
    families = Counter()
    for k in range(1, 4):
        for A in combinations(masks, k):
            H = (1 << n)-1
            for S in A:
                H &= S
            if 2*H.bit_count() > n:
                lengths = tuple(sorted(S.bit_count() for S in A))
                families[lengths, H.bit_count()] += 1
                assert k <= 2
    tri = 3*n//4
    five = 5*n//8
    keys = [((tri,), tri), ((five,), five), ((tri, tri), five),
            ((tri, tri), 9*n//16), ((five, tri), 9*n//16)]
    assert not set(families).difference(keys)
    return [1] + [families[key] for key in keys]


def overlaps():
    """Enumerate every assignment, including the gap below 15/32."""
    cases = defaultdict(list)
    for a in (3, 5, 7, 9):
        for b in range(a, 10, 2):
            for j in range(a+1):
                for e in range(j//2+1):
                    if a == b == j and e == 0:
                        continue
                    total = 1 << (a+b-j)
                    A = (1 << a)-1
                    B = ((1 << b)-1) << (a-j)
                    E = ((1 << e)-1) << (a-j)
                    success = sum(1 for v in range(total)
                                  if abs(2*(v & A).bit_count()-a) == 1
                                  and abs(2*((v ^ E) & B).bit_count()-b) == 1)
                    cases[F(success, total)].append((a, b, j, e))
    assert sum(map(len, cases.values())) == 126
    assert max(rate for rate in cases if rate < ETA) == F(7, 16)
    for rate in sorted(cases, reverse=True):
        if rate >= ETA:
            print(f"  overlap {rate}", *cases[rate])
    accepted = [x for x in signs(9) if abs(sum(x)) == 1]
    assert rank(accepted) == 9 and F(len(accepted), 256) == F(63, 128)


def star(t):
    return tuple(comb(t+1, k+1)*2**(t-k) for k in range(t+1))


def check_marks(r, t, marks):
    m = r-2
    for x in range(r):
        val = Counter()
        for poly, n in marks.items():
            val[sum(c*x**j for j, c in enumerate(poly))] += n
        target = Counter({(x-1)**(m+1-t)*(x-2)**t: 2*(t+1)})
        if m > t:
            target[(x-1)**(m-t)*((x-1)**t + (x-2)**(t+1))] += m-t
        assert val == target


def direct_distribution(r):
    """Expand the probability formulas of WhitneyReview in powers with exponent N."""
    result = defaultdict(Counter)
    m, K = r-2, r*(r-1)
    h, z = F(1, 2), F(9, 16)
    C4, C5, C6 = [comb(r, k) for k in (4, 5, 6)]
    result[h]["copy"] = K
    result[h][58, 56, 28, 8, 1] = 58*C4
    result[h][36, 26, 8, 1] = 2160*C5
    result[h][20, 8, 1] = 2400*C6
    for t in range(2, m+1):
        for i in range(m-t+1):
            c = K*comb(m, t)*(-1)**i*comb(m-t, i)*2**(t+i)
            result[h + F(1, 2**(t+i+1))][star(t)] += c
            result[h][star(t)] -= c
        if t == 2:
            result[h][star(t)] -= 192*C4 + 2880*C5
    for s in (3, 5, 7, 9):
        result[F(comb(s, s//2), 2**(s-1))][s+1, 1] += 2**(s-1)*comb(r, s)
    result[1][1,] = 1
    for rate, by_kind in result.items():
        disjoint = 160*C6*(rate == z)
        overlap = 240*C5*(rate == z) - 2160*C5*(rate == h)
        contained = 160*C5*(rate == z) - 1440*C5*(rate == h)
        by_kind[16, 8, 1] += disjoint
        by_kind[15, 7, 1] += overlap + contained
        by_kind[4, 1] -= sum(t*by_kind[star(t)] for t in range(2, m+1))
        by_kind[4, 1] -= 2*disjoint + 2*overlap + contained
        by_kind[4, 1] -= (rate == h)*(192*C4 + 5760*C5 + 1920*C6 + 2*m*K)
        by_kind[6, 1] -= contained + (rate == h)*(720*C5 + 2880*C6)
        by_kind[1,] += (rate == 1) - sum(by_kind.values())
    return result


def compare_capacity(coeff):
    """Only after the independent enumeration, read the retained rank-six counts."""
    census = defaultdict(Counter)
    for line in Path(__file__).with_name("next_joint.txt").read_text().splitlines():
        a, b, q, cells = map(int, line.split())
        for x in range(30, a+1):
            factor = F(720*(-1)**(a-x)*cells, factorial(x-1)*factorial(a-x)*factorial(b-1))
            row = census[F(x, 64)]
            row[q-7, 0] += (-1)**(b-7)*factor
            row[q-7, 1] += (b == q)*factor
    for x in range(30, 65):
        rate = F(x, 64)
        assert coeff[rate] == census[rate]
    print("All bases 30 through 64 agree with the retained joint census at each excess.")


def endpoint_check():
    """Check remaining eight-coordinate type with no rank-eight lattice enumeration."""
    rows = signs(8)
    H = [v for v in rows if abs(sum(v[:3])) == abs(sum(v[3:])) == 1]
    assert F(len(H), len(rows)) == ETA and all(rank(H[:i]+H[i+1:]) == 8 for i in range(len(H)))
    forms = []
    for f, a in candidates(8):
        if all(abs(sum(x*y for x,y in zip(v, f))) == a for v in H):
            forms.append(f)
    assert forms == [(1, 1, 1, 0, 0, 0, 0, 0), (0, 0, 0, 1, 1, 1, 1, 1)]
    P = subspace_data(forms, 8)[0]
    assert P == (24, 10, 1)
    for r in (8, 9):
        delta = [g(P, r)[i] - g((4, 1), r)[i] - g((6, 1), r)[i] + r for i in range(2)]
        assert [ETA*3584*a for a in delta] == [70*(r+2), 70*(15*r-8)]

def half_coefficient(r):
    if r == 2:
        return F(-1), F(-1)
    return (
        F(comb(r, 4)*(-3*r-4) + comb(r, 5)*(-60*r-180) + comb(r, 6)*(120*r+240)
          - r*(r-1), 2*r),
        F(comb(r, 4)*(-25*r+20) + comb(r, 5)*(-1020*r+780) + comb(r, 6)*(1560*r-720)
          - r*(r-1)*(-1)**(r-2), 2*r),
    )


def check(r):
    rows = signs(r)
    n = len(rows)
    full = (1 << n)-1
    cover, copies = test_masks(r, rows)
    sizes, rep = lattice(r, rows, cover)
    print(f"r={r} generated {len(rep)} closed domains in {len(sizes)} orbits")
    differences = {}
    linear = {}
    endpoints = defaultdict(lambda: [F(0)]*4)
    tally = defaultdict(Counter)
    incidences = defaultdict(Counter)
    coeff = defaultdict(lambda: Counter())
    distribution = defaultdict(Counter)
    for H in sorted(sizes, key=int.bit_count, reverse=True):
        value = Counter()
        terms = [F(0)]*4
        kind = Counter()
        sets = [S for S in cover if H & ~S == 0]
        supersets = {full}
        for S in sets:
            supersets.update({A & S for A in supersets})
        assert H in supersets
        supersets.remove(H)
        rate = F(H.bit_count(), n)
        if any(S in copies for S in sets):
            assert H in copies and rate == F(1, 2)
            kind["copy"] = 1
        else:
            assert rank(rows[j] for j in indices(H)) == r
            forms = [v for S in sets for v in cover[S]]
            t = len(forms)
            P, G, marks = subspace_data(forms, r)
            if t > 0 and P == star(t):
                check_marks(r, t, marks)
            p = sum((-1)**i*c for i,c in enumerate(P))
            terms[0], terms[2] = F(p, P[0]), F(1, P[0])
            terms[1], terms[3] = G[0]-r*terms[0], G[1]-r*terms[2]
            for entry, number in enumerate(G):
                value[t, entry] = number
            kind[P] = 1
            if rate == F(1, 2):
                core = active(r, H, rows)
                k = len(core)
                b = comb(r, k)
                assert sizes[H] % b == 0
                tally[k][sizes[H]//b, P] += 1
                events = [S for S in sets for _ in cover[S]]
                for i, count in enumerate(incidence(events, n)):
                    incidences[k][i] += count*(sizes[H]//b)
                if k == 6:
                    x = {tuple(rows[j][a]*rows[j][core[0]] for a in core) for j in indices(H)}
                    assert len(x) == 16 and all(rank(x-{v}) == 6 for v in x)
        for T in supersets:
            f, g = differences[rep[T]]
            value.subtract(f)
            kind.subtract(g)
            terms = [a-b for a,b in zip(terms, linear[rep[T]])]
        linear[H] = terms
        if rate == ETA:
            k = len(active(r, H, rows))
            b = comb(r, k)
            assert sizes[H] % b == 0
            multiplicity = sizes[H]//b
            if k == r:
                print("   eta support", k, "domains", multiplicity, "P", P,
                      "affine", *(str(x) for x in terms))
            for i, a in enumerate(terms):
                endpoints[k][i] += multiplicity*a*ETA
        differences[H] = value, kind
        for key, number in value.items():
            coeff[rate][key] += number*sizes[H]*rate/r
        for key, number in kind.items():
            distribution[rate][key] += number*sizes[H]
    expected = {
        4: ([32, 24, 2], (58,56,28,8,1), [58,192,0,192,0,0]),
        5: ([960,480,480,240], (36,26,8,1), [2160,5760,720,2880,2160,1440]),
        6: ([1920,480], (20,8,1), [2400,1920,2880,0,0,0]),
    }
    for k, (counts, P, table) in expected.items():
        if k <= r:
            assert tally[k] == Counter((c, P) for c in counts)
            assert [incidences[k][i] for i in range(6)] == table
    for rate in sorted(coeff, reverse=True):
        assert sum(distribution[rate].values()) == int(rate == 1)
        if rate > F(1, 2):
            continue
        c = coeff[rate]
        pair = tuple(sum(v for (t, j), v in c.items() if j == i) for i in range(2))
        print(f"  coefficient at {rate} is ({pair[0]}, {pair[1]})")
        if rate == F(1, 2):
            assert pair == half_coefficient(r)
        else:
            assert rate == ETA and all(pair)
    probability = direct_distribution(r)
    for rate in set(distribution) | set(probability):
        if rate > ETA:
            assert distribution[rate] == probability[rate]
    for k, vec in sorted(endpoints.items()):
        assert vec == {
            6: [-240, -690, -4815, 3615],
            7: [F(x, 8) for x in (1155,1785,14175,-1785)],
        }[k]
        print("  total / C(r,k) times r for k =", k, *(str(x) for x in vec))
    return coeff


def g(P, r):
    first = sum((-1)**j*(r+j)*a for j, a in enumerate(P))
    return [F(first, P[0]), F(r+len(P)-1, P[0])]


def algebra():
    by_d = []
    for r in range(2, 66):
        probs = direct_distribution(r)
        for rate in (F(1, 2), F(63, 128)):
            W = [sum(n*g(P, r)[j] for P, n in probs[rate].items() if P != "copy")*rate/r
                 for j in range(2)]
            if rate == F(1, 2):
                assert tuple(W) == half_coefficient(r)
                if r >= 9:
                    assert min(W) > 0
                if r <= 9:
                    by_d.append(tuple(map(str, W)))
            else:
                assert W == [F(63*comb(r, 9)*c, 5*r) for c in (-r-1, 1-9*r)]
        # Evaluate every direct probability coefficient before any mark weighting.
        for u, values in probs.items():
            assert sum(values.values()) == int(u == 1)
        m = r-2
        copy = []
        for j in range(2):
            copy.append(sum((-1)**(m-t)*2**t*comb(m, t)*g(star(t), r)[j]
                            for t in range(m+1)))
        assert copy == ([1, (-1)**m] if m else [2, 2])
    print("Half coefficient table for d=1,...,8", by_d)
    print("Probability balance, parity, half and 63/128 formulas agree for r=2,...,65.")
    for n in range(6, 40):
        for d in range(6, n+1):
            m, N = d-1, n+1
            p = F(1, 2**m)
            by_support = Counter()
            for j in range(1, N+1):
                v = F(d*comb(N, j), 2**n)*p**j
                by_support[j] += v*F(N-j, N)
                by_support[N-j] += v*F(j, N)
            assert sum(by_support.values()) == F(d, 2**n)*((1+p)**N-1)
            for s in range(1, n+1):
                assert by_support[s] == F(d*comb(n, s)*(2**(m*(s-1))+2**(m*(n-s))), 2**(d*n))
    print("Book support identity passed for 6 <= d <= n <= 39.")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Assertions required")
    overlaps()
    endpoint_check()
    for dimension in range(1, 7):
        values = check(dimension+1)
    compare_capacity(values)
    algebra()
