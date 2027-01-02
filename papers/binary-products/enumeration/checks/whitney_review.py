"""Exact finite checks for WhitneyReview.md. Run from the enumeration directory."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial
from pathlib import Path


def pmf(m):
    return [(2*i-m, F(comb(m, i), 2**m)) for i in range(m+1)]


def tails(m, x):
    return sum(p for y, p in pmf(m) if abs(x+y) == 1)


def pair_masses():
    data = {}
    for u, v in combinations_with_replacement((3, 5, 7, 9), 2):
        for j in range(u+1):
            for k in range(j//2+1):
                if u == v == j and not k:
                    continue
                data[u, v, j, k] = sum(
                    p*q*tails(u-j, x+y)*tails(v-j, x-y)
                    for x, p in pmf(j-k)
                    for y, q in pmf(k)
                )
    assert {a for a, q in data.items() if q == F(5, 8)} == {(3, 3, 2, 0)}
    assert {a for a, q in data.items() if q == F(9, 16)} == {
        (3, 3, 0, 0), (3, 3, 1, 0), (3, 5, 3, 0),
    }
    assert {a for a, q in data.items() if q == F(1, 2)} == {
        (3, 3, 2, 1), (3, 3, 3, 1), (3, 5, 2, 0), (5, 5, 4, 0),
    }
    assert all(q in (F(5, 8), F(9, 16), F(1, 2)) or q <= F(15, 32) for q in data.values())
    assert max(q for (u, v, j, k), q in data.items() if v == 9) == F(105, 256)
    print(f"{len(data)} signed overlap cases including length 9.")
    for threshold in sorted(set(data.values()), reverse=True):
        if threshold >= F(15, 32):
            print(threshold, *(a for a, q in data.items() if q == threshold))


def rank(rows):
    basis = {}
    for row in rows:
        v = list(map(F, row))
        for i in range(len(v)):
            p = v[i]
            if not p:
                continue
            if i not in basis:
                basis[i] = tuple(x/p for x in v)
                break
            v = [x-p*y for x, y in zip(v, basis[i])]
    return len(basis)


def points(r):
    return [(1,) + bits for bits in product((-1, 1), repeat=r-1)]


def axes(r):
    return [tuple(int(i == j) for j in range(r)) for i in range(r)]


def bitset(arr):
    return sum(int(x) << i for i, x in enumerate(arr))


def ids(mask):
    return [j for j in range(mask.bit_length()) if mask >> j & 1]


def invert(base):
    r = len(base)
    b = [list(map(F, x + y)) for x, y in zip(base, axes(r))]
    for i in range(r):
        j = next(j for j in range(i, r) if b[j][i])
        b[i], b[j] = b[j], b[i]
        b[i] = [x/b[i][i] for x in b[i]]
        for k in range(r):
            if i != k:
                p = b[k][i]
                b[k] = [x-p*y for x, y in zip(b[k], b[i])]
    return [row[r:] for row in b]


def dot(x, y):
    return sum(a*b for a, b in zip(x, y))


def orient(x):
    s = next(v for v in x if v)
    return tuple(x) if s > 0 else tuple(-a for a in x)


def formspace(rows):
    r = len(rows[0])
    base = []
    for x in rows:
        if rank(base + [x]) > len(base):
            base.append(x)
        if len(base) == r:
            break
    assert len(base) == r
    b = invert(base)
    forms = set()
    for y in points(r):
        f = orient(tuple(dot(v, y) for v in b))
        if all(abs(dot(x, f)) == 1 for x in rows):
            forms.add(f)
    assert set(axes(r)) <= forms
    return sorted(forms - set(axes(r)))


def support(r, mask):
    cube = points(r)
    ix = {x: i for i, x in enumerate(cube)}

    def toggle(x, j):
        return orient(tuple(-s if j == i else s for i, s in enumerate(x)))

    return [
        j for j in range(r)
        if any(not mask >> ix[toggle(cube[i], j)] & 1 for i in ids(mask))
    ]


def active_domains(r):
    """Candidates after the analytic minimal-witness and support reduction."""
    cube = points(r)
    half = 2**(r-2)
    out = set()
    if r == 4:
        for x in combinations(range(len(cube)), half):
            if rank([cube[i] for i in x]) == 4:
                out.add(sum(2**i for i in x))
    forms = []
    for k in (3, 5):
        for subset in combinations(range(r), k):
            for vals in points(k):
                forms.append(bitset(
                    abs(sum(x[i]*s for i, s in zip(subset, vals))) == 1
                    for x in cube
                ))
    for a, b in combinations(forms, 2):
        if (a & b).bit_count() == half:
            out.add(a & b)
    for a, b, c in combinations(forms, 3):
        if (a & b & c).bit_count() == half:
            out.add(a & b & c)
    return {
        mask for mask in out
        if len(support(r, mask)) == r and rank([cube[i] for i in ids(mask)]) == r
    }


def orbit(r, mask):
    cube = points(r)
    ix = {x: i for i, x in enumerate(cube)}
    out = set()
    for perm in permutations(range(r)):
        p = [ix[orient(tuple(cube[i][j] for j in perm))] for i in ids(mask)]
        out.update(sum(1 << (i ^ s) for i in p) for s in range(len(cube)))
    return out


def power_poly(r, extras):
    tests = axes(r) + list(extras)
    return tuple(
        sum(rank(rows) == r for rows in combinations(tests, r+k))
        for k in range(len(extras)+1)
    )


def weight(p):
    """(a,b,c,d) encodes G=(ar+b,cr+d) with unused axes allowed."""
    return (
        F(sum((-1)**j*v for j, v in enumerate(p)), p[0]),
        F(sum(j*(-1)**j*v for j, v in enumerate(p)), p[0]),
        F(1, p[0]),
        F(len(p)-1, p[0]),
    )


def combine(terms):
    return tuple(sum(s*v[j] for s, v in terms) for j in range(4))


def boundary_value(r, mask):
    cube = points(r)
    rows = [cube[i] for i in ids(mask)]
    if r == 6:
        assert all(rank(part) == r for part in combinations(rows, len(rows)-1))
    forms = formspace(rows)
    good = [bitset(abs(dot(v, f)) == 1 for v in cube) for f in forms]
    allmask = (1 << len(cube))-1
    polys, accepted = {}, {}
    for k in range(1 << len(forms)):
        current = allmask
        for j in ids(k):
            current &= good[j]
        polys[k] = power_poly(r, [forms[i] for i in ids(k)])
        accepted[k] = current
    assert current == mask
    dense = Counter()
    for k, v in accepted.items():
        if not k or v.bit_count() <= len(cube)//2:
            continue
        sets = [{i for i, c in enumerate(forms[j]) if c} for j in ids(k)]
        dense[tuple(sorted(map(len, sets))) + (len(set.intersection(*sets)),)] += 1
    by_size = []
    for t in range(len(forms)+1):
        diff = {}
        for k, p in polys.items():
            diff[k] = combine(
                [(int(k.bit_count() == t), weight(p))]
                + [(-1, v) for u, v in diff.items() if u & k == u]
            )
        by_size.append(combine([(1, v) for k, v in diff.items() if accepted[k] == mask]))
    return polys[max(polys)], dense, by_size, forms


def boundary_check():
    expected = {
        4: (58, (58, 56, 28, 8, 1), (-3, -4, -25, 20)),
        5: (2160, (36, 26, 8, 1), (-60, -180, -1020, 780)),
        6: (2400, (20, 8, 1), (120, 240, 1560, -720)),
    }
    dense = {
        4: {(3, 3): 192, (3, 3, 2): 192},
        5: {(3, 3): 5760, (5, 5): 720, (3, 3, 2): 2880, (3, 3, 1): 2160, (3, 5, 3): 1440},
        6: {(3, 3): 1920, (5, 5): 2880},
    }
    orbit_sizes = {4: [2, 24, 32], 5: [240, 480, 480, 960], 6: [480, 1920]}
    result = {}
    for r in (4, 5, 6):
        domains = active_domains(r)
        count, poly, want = expected[r]
        assert len(domains) == count
        print(f"{count} domains on {r} active coordinates.")
        aggregate = Counter()
        sizes = []
        total = [(0, 0, 0, 0)] * len(poly)
        while domains:
            mask = min(domains)
            orb = orbit(r, mask)
            assert orb <= domains
            domains.difference_update(orb)
            p, hist, z, extras = boundary_value(r, mask)
            assert p == poly
            sizes.append(len(orb))
            for k, v in hist.items():
                aggregate[k] += v*len(orb)
            total = [combine([(1, a), (len(orb), v)]) for a, v in zip(total, z)]
            print(f"    {len(orb)} with P={p} and extras")
            for f in extras:
                print("       ", *(str(q) for q in f))
        assert sorted(sizes) == orbit_sizes[r]
        assert dict(aggregate) == dense[r]
        result[r] = total
        summed = combine([(1, z) for z in total])
        assert summed == want
        print("    half difference summed", *(str(q) for q in summed))
    return result


def half_terms(d, by_size):
    """Compute half-rate coefficients separately at each richness t."""
    r, m = d+1, d-1
    for t in range(max(m, 4)+1):
        a, b, c, e = combine([
            (comb(r, h), data[t]) for h, data in by_size.items() if t < len(data)
        ])
        factor = (-1)**abs(m-t)*comb(m, t)*F(r*(r-1), t+1)
        deficiency = (factor*(d*(2**(t+1)-1)+t+1), factor*(r+t))
        yield F(a*r+b-deficiency[0], 2*r), F(c*r+e-deficiency[1], 2*r)


def half_closed(d):
    if d == 1:
        return F(-1), F(-1)
    r = d+1
    return (
        F((-3*r-4)*comb(r, 4) - (60*r+180)*comb(r, 5)
          + (120*r+240)*comb(r, 6) - r*(r-1), 2*r),
        F((-25*r+20)*comb(r, 4) + (-1020*r+780)*comb(r, 5)
          + (1560*r-720)*comb(r, 6) - (-1)**(r-2)*r*(r-1), 2*r),
    )


def census_check(by_size):
    for d in range(1, 50):
        terms = list(half_terms(d, by_size))
        assert tuple(map(sum, zip(*terms))) == half_closed(d)
    path = Path("inputs/upstream/coefficients.txt")
    table = [tuple(map(int, line.split())) for line in path.read_text().splitlines()]
    for d in range(1, 6):
        x = 2**(d-1)
        raw = sum(
            F((-1)**(j-d+i+1-x)*v, factorial(j)*factorial(x-1)*factorial(i+1-x))
            for k, i, j, v in table if k == d and i+1 >= x
        )
        assert raw*factorial(d) == half_closed(d)[0]
    actual = {}
    for line in Path("checks/next_joint.txt").read_text().splitlines():
        a, b, q, count = map(int, line.split())
        if a < 32:
            continue
        c = F((-1)**(a-32)*count*factorial(6), factorial(b-1)*factorial(31)*factorial(a-32))
        w, v = actual.get(q-7, (0, 0))
        actual[q-7] = (w+(-1)**(b-7)*c, v+(b == q)*c)
    for t, pair in enumerate(half_terms(6, by_size)):
        assert actual.pop(t, (0, 0)) == pair
        print("    rank 6, t =", t, "normalized half pair", *pair)
    assert not any(any(v) for v in actual.values())
    powers = Path("checks/next_powers.txt").read_text().splitlines()
    assert next(tuple(F(v)*720 for v in row.split()[1:]) for row in powers if row.startswith("32 ")) == half_closed(6)
    print("Half terms agree with rank 1 to 5 first-kind data, and rank 6 both kinds by richness.")
    print("Half terms summed by richness agree with the closed formula through rank 49.")


def occupation_check():
    for d in range(3, 12):
        m = d-1
        for t in range(2, m+1):
            for n in range(d, d+14):
                nrows = n+1
                direct = F(0)
                for j in range(1, nrows+1):
                    p = F(1, 2**(j-1))
                    direct += comb(nrows, j)*comb(m, t)*p**t*(1-p)**(m-t)
                direct *= F(2*d, 2**(t+nrows))
                expansion = F(d*comb(m, t), 2**n)*sum(
                    comb(m-t, k)*(-2)**k*((1+F(1, 2**(t+k)))**nrows-1)
                    for k in range(m-t+1)
                )
                assert direct == expansion
                if t == m:
                    assert direct == F(d, 2**n)*((1+F(1, 2**m))**nrows-1)
    print("Book terms from occupancy agree with binomial expansion for d=3..11, n=d..d+13.")


def direct_coeff(d, rate):
    """Normalize the distribution formula at a prescribed exponential rate."""
    r = d+1
    m = d-1
    k = r*(r-1)
    h = int(rate == F(1, 2))
    z = int(rate == F(9, 16))
    c4, c5, c6 = (comb(r, i) for i in (4, 5, 6))
    failure = k*h
    disjoint = 160*c6*z
    once = 240*c5*z-2160*c5*h
    contained = 160*c5*z-1440*c5*h
    stars = {}
    for t in range(2, m+1):
        stars[t] = k*comb(m, t)*2**t*sum(
            comb(m-t, i)*(-2)**i*(int(rate == F(1, 2)+F(1, 2**(t+i+1)))-h)
            for i in range(m-t+1)
        )
        if t == 2:
            stars[t] -= (192*c4+2880*c5)*h
    singles = {
        s: 2**(s-1)*comb(r, s)*int(rate == F(comb(s, s//2), 2**(s-1)))
        for s in (3, 5, 7, 9)
    }
    singles[3] -= (
        sum(t*v for t, v in stars.items())+2*disjoint+2*once+contained
        +(192*c4+5760*c5+1920*c6+2*m*k)*h
    )
    singles[5] -= contained + (720*c5+2880*c6)*h
    entries = [
        (58*c4*h, (58, 56, 28, 8, 1)),
        (2160*c5*h, (36, 26, 8, 1)),
        (2400*c6*h, (20, 8, 1)),
        (disjoint, (16, 8, 1)),
        (once+contained, (15, 7, 1)),
    ]
    entries.extend((v, (s+1, 1)) for s, v in singles.items())
    for t, v in stars.items():
        entries.append((v, tuple(2**i*comb(t+1, i) for i in range(t, -1, -1))))
    entries.append((int(rate == 1)-failure-sum(v for v, p in entries), (1,)))
    result = {}
    for v, p in entries:
        if v:
            t = len(p)-1
            a, b, c, e = weight(p)
            w, f = result.get(t, (0, 0))
            result[t] = (w+rate*v*(a*r+b)/r, f+rate*v*(c*r+e)/r)
    return {k: v for k, v in result.items() if any(v)}


def closed_rates(d):
    def fall(j):
        return comb(d, j)*factorial(j)

    r = d+1
    common = F(63*comb(r, 9), 5*r)
    rates = {
        F(1): (F(1), F(1)),
        F(3, 4): (-F(fall(2)*(d+2), 8), -F(fall(2)*(3*d+2), 8)),
        F(5, 8): (F(fall(3)*(-2*d*d+17*d+57), 144), F(fall(3)*(-10*d*d+127*d+69), 144)),
        F(9, 16): (F(fall(4)*(d*d+12*d+24), 128), F(fall(4)*(9*d*d+66*d+40), 128)),
        F(35, 64): (-F(fall(6)*(d+2), 1152), -F(fall(6)*(7*d+6), 1152)),
        F(1, 2): half_closed(d),
        F(63, 128): (common*(-r-1), common*(1-9*r)),
    }
    for t in range(4, d):
        q = F(1, 2)+F(1, 2**(t+1))
        k = (-1)**t*q*d*comb(d-1, t)/(t+1)
        rates[q] = (k*(r+t), k*(d*(2**(t+1)-1)+t+1))
    return rates


def direct_check(by_size):
    for d in range(1, 25):
        for q, expected in closed_rates(d).items():
            actual = direct_coeff(d, q)
            assert tuple(map(sum, zip(*actual.values(), (0, 0)))) == expected
            if q == F(1, 2):
                assert actual == {t: v for t, v in enumerate(half_terms(d, by_size)) if any(v)}
    print("Direct distribution agrees with all closed terms down through 63/128 for d=1..24.")
    table = [tuple(map(int, line.split())) for line in Path("checks/next_joint.txt").read_text().splitlines()]
    for x in range(31, 65):
        actual = {}
        for a, b, q, count in table:
            if a < x:
                continue
            c = F((-1)**(a-x)*count*factorial(6), factorial(b-1)*factorial(x-1)*factorial(a-x))
            w, v = actual.get(q-7, (0, 0))
            actual[q-7] = (w+(-1)**(b-7)*c, v+(b == q)*c)
        assert {t: v for t, v in actual.items() if any(v)} == direct_coeff(6, F(x, 64))
    print("Direct distribution agrees with rank 6 both kinds by richness for every x=31..64.")


def center_check():
    for m in range(2, 10):
        for n in range(m+1, m+13):
            rows = n+1
            counts = Counter()
            for j in range(1, rows+1):
                w = F(comb(rows, j), 2**(m*j))
                counts[j] += w*F(rows-j, rows)
                counts[rows-j] += w*F(j, rows)
            assert counts[0] == F(1, 2**(m*rows))
            for s in range(1, n+1):
                inside = 2**(m*(s-1))
                outside = 2**(m*(n-s))
                assert counts[s] == F(comb(n, s)*(inside+outside), 2**(m*n))
    print("Center weights for m=2..9 agree with direct split and disjoint binary pattern counts.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Enable Python assertions")
    pair_masses()
    values = boundary_check()
    census_check(values)
    direct_check(values)
    center_check()
    occupation_check()
