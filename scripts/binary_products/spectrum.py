"""Independent exact checks for reduced sign matrices in the strict product spectrum."""

from collections import Counter
from functools import cache
from itertools import combinations, combinations_with_replacement, permutations, product
from math import comb, factorial, gcd, isqrt, lcm, perm


def cube(d):
    return [(1, *x) for x in product((-1, 1), repeat=d-1)]


def primitive(v):
    d = gcd(*v)
    if not d:
        return v
    if next(x for x in v if x) < 0:
        d = -d
    return tuple(x//d for x in v)


def eliminate(v, u, j):
    if not v[j]:
        return v
    return primitive(tuple(u[j]*x - v[j]*y for x, y in zip(v, u, strict=True)))


def echelon(rows):
    """Reduced echelon basis over Q, kept as primitive integer rows."""
    pivots = {}
    for v in rows:
        for i, u in pivots.items():
            v = eliminate(v, u, i)
        if any(v):
            j = next(i for i, x in enumerate(v) if x)
            for i, u in pivots.items():
                pivots[i] = eliminate(u, v, j)
            pivots[j] = primitive(v)
    return pivots


@cache
def small_forms():
    """Non-ternary forms on up to six coordinates, above density 3/8."""
    found = set()
    for t in range(2, 7):
        # Cramer's rule. Each sign determinant is divisible by 2^(t-1).
        limit = isqrt(t**t)//2**(t-1)
        for nums in combinations_with_replacement(range(1, limit+1), t):
            values = [(abs(sum(a*b for a, b in zip(nums, x, strict=True))), x) for x in cube(t)]
            for den in range(1, limit+1):
                if gcd(den, *nums) != 1 or nums == (den,)*t:
                    continue
                good = [x for v, x in values if v == den]
                if 8*len(good) > 3*len(values) and len(echelon(good)) == t:
                    found.add((nums, den))
    assert len(found) == 6
    return found


def minimum(r):
    # Above 15/32 non-ternary coefficients force at most four nonzero terms.
    return 2**(r-1)*(12 if r <= 6 else 15)//32+1


def domains(r, points):
    """Projective non-coordinate forms attaining signs on enough pivot rows."""
    shapes = small_forms() | {((1,)*t, 1) for t in range(3, r+1, 2)}
    output = []
    for weights, den in sorted(shapes):
        t = len(weights)
        if t > r:
            continue
        volume = 2**(r-t)*sum(abs(sum(a*b for a, b in zip(x, weights, strict=True))) == den
                              for x in cube(t))
        if volume < minimum(r):
            continue
        variants = {weights} if len(set(weights)) == 1 else set(permutations(weights))
        for indices in combinations(range(r), t):
            support = sum(1 << i for i in indices)
            for signs, nums in product(cube(t), sorted(variants)):
                terms = [(i, a*b) for i, a, b in zip(indices, signs, nums, strict=True)]
                mask = sum(1 << j for j, x in enumerate(points)
                           if abs(sum(x[i]*s for i, s in terms)) == den)
                assert mask.bit_count() == volume
                output.append((mask, support, (weights, den)))
    return output


def rooted(forms, low):
    """One fixed compatible extra form of each shape up to signed symmetry."""
    for shape, count in Counter(s for _, _, s in forms).items():
        root = next(mask for mask, _, s in forms if s == shape)
        local = [(mask, s) for mask, s, _ in forms if (mask & root).bit_count() >= low]
        sets = {root}
        for mask, _ in local:
            sets.update({z for x in sets if (z := x & mask).bit_count() >= low})
        yield count, local, sets


@cache
def orders(r, extra):
    """Count orders of the r pivots interspersed with j allowed distinct forms."""
    dp = [[0]*(len(extra)+1) for _ in range(1 << r)]
    dp[0][0] = 1
    for mask, row in enumerate(dp):
        available = sum(s & mask == s for s in extra)
        for j in range(available):
            row[j+1] += row[j]*(available-j)
        for i in range(r):
            if not mask & (1 << i):
                target = dp[mask | (1 << i)]
                for j in range(available+1):
                    target[j] += row[j]
    assert dp[-1][0] == factorial(r)
    return dp[-1]


def schedules(r, extra):
    # Relabelling equalizes many cache keys. All pivot orders are counted.
    bits = sorted((1 << i for i in range(r)), key=lambda v: sum(bool(v & s) for s in extra))
    masks = tuple(sorted(sum(1 << i for i, v in enumerate(bits) if v & s) for s in extra))
    return orders(r, masks)


def spanning_subsets(r, mask, low, planes):
    """Count spanning subsets by size and, for r >= 6, cuts of one or two rows."""
    size = mask.bit_count()
    inside = Counter((mask & h).bit_count() for h in planes if (mask & h).bit_count() >= low-2)
    if size in inside:
        return {}
    counts = {}
    for a in range(low, size+1):
        total = comb(size, a)-sum(m*comb(n, a) for n, m in inside.items())
        if r >= 6 and 8*(a-2) > 3*2**(r-1):
            # In this range, at most one signed pair plane can contain a-2 points.
            for e in (1, 2):
                value = sum(m*comb(n, a-e)*comb(size-n, e) for n, m in inside.items())
                total -= value
                if value:
                    counts[a, e] = value
        if total:
            counts[a, 0] = total
    return counts


def census(r):
    """Count by rows, columns, capacity and size of the short deletion set."""
    points = cube(r)
    low = minimum(r)
    planes = [sum(1 << j for j, x in enumerate(points) if x[u] == sign*x[v])
              for u, v in combinations(range(r), 2) for sign in (-1, 1)]
    totals = Counter()
    for multiplicity, local, masks in rooted(domains(r, points), low):
        previous = {}
        for mask in sorted(masks, key=int.bit_count):
            size = mask.bit_count()
            exact = spanning_subsets(r, mask, low, planes)
            if not exact:
                continue
            # A smaller closed subset satisfies at least one additional form.
            smaller, extra = set(), []
            for dom, support in local:
                sub = mask & dom
                if sub == mask:
                    extra.append(support)
                elif sub in previous:
                    smaller.add(sub)
                    smaller.update(previous[sub][1])
            for sub in smaller:
                for key, count in previous[sub][0].items():
                    exact[key] -= count
            assert min(exact.values()) >= 0
            assert sum(v for (a, _), v in exact.items() if a == size) == 1
            previous[mask] = exact, smaller
            for j, ways in enumerate(schedules(r, extra)):
                if j:
                    for (a, e), count in exact.items():
                        totals[a, r+j, r+len(extra), e] += multiplicity*count*ways
    result = Counter()
    for (a, b, c, e), value in totals.items():
        # Each row set has c-r choices of the rooted form. Average over pivot orders.
        num = value*factorial(a)*2**(a+b-r)
        den = (c-r)*factorial(r)
        assert num % den == 0
        if num:
            result[a, b, c, e] = num//den
    return result


def limits(h):
    ordinary = 2**(h-1)
    local = 3*(h+2)*ordinary//2
    return max(local, (2*h-1)*(ordinary+2)), max(local, (2*h-2)*(ordinary+4))


def spectrum(h):
    cutoff = limits(h)[1]
    for b, e in ((2*h, 1), (2*h-1, 1), (2*h-1, 2)):
        for a in range(cutoff//b+1, 2**(h-1)+e+1):
            yield a, b, e


def coefficient(h, a, b, e):
    return comb(a, e)*perm(b, h)*2**(a+h-1)*perm(2**(h-1), a-e)


def check_spectrum(r, census):
    h = r-1
    o = 2**(h-1)
    d, d2 = limits(h)
    # Given the level-two bound for b > 2h, the census covers the whole strict slice.
    assert d2//(2*h)+1 >= minimum(r)
    if r == 6:
        assert (minimum(r)-1)**2 <= d2
    expected = {(a, b, 2*h+1-e, e): coefficient(h, a, b, e) for a, b, e in spectrum(h)}
    strict = {k: v for k, v in census.items() if k[0] >= k[1] and k[0]*k[1] > d2}
    assert strict == expected
    above = {(a, b) for a, b, _, _ in strict if a*b > d}
    assert above == {(a, 2*h) for a in range(d//(2*h)+1, o+2)}
    products = sorted({a*b for a, b, _, _ in census if a >= b}, reverse=True)
    assert products[:2] == [2*h*(o+1), max(2*h*o, d)]
    assert d in products and d2 in products
    if r == 9:
        assert strict[129, 15, 15, 2] == 64*strict[129, 15, 16, 1]
    print(f"rank {r}: rows >= {minimum(r)}, D={d}, D2={d2}, two largest products={products[:2]}, "
          f"strict strata={len(strict)}, distinct sizes={len({k[:2] for k in strict})}")


def below_cutoff(censuses):
    six = censuses[6]
    # At 16 by 10 there is a further population with no short deletion.
    shared = coefficient(5, 16, 10, 1)
    assert six[16, 10, 10, 1] == shared
    assert 32*six[16, 10, 10, 0] == 5*shared
    for e in (1, 2):
        assert six[17, 9, 11-e, e] == coefficient(5, 17, 9, e)
    five = sum(v for (a, b, _, _), v in censuses[5].items() if (a, b) == (9, 7))
    assert 15*five == 17*sum(coefficient(4, 9, 7, e) for e in (1, 2))
    print("Below cutoff at rank 6, 16x10: short deletion and no short deletion in ratio 32:5")


def arithmetic():
    for h in range(5, 129):
        o = 2**(h-1)
        d, d2 = limits(h)
        local = 3*(h+2)*o//2
        assert (d == local) == (h <= 7)
        assert (d2 == local) == (h <= 9)
        assert (d > 2*h*o, d == 2*h*o) == (h == 5, h == 6)
        assert 4*h*h <= d2 <= d < 2*h*(o+1)
        assert max(b*(o+2**(2*h-b)) for b in range(h+2, 2*h)) == d
        assert max(b*(o+2**(2*h-b)) for b in range(h+2, 2*h-1)) == d2
        assert d2//(2*h)+1-2 > 3*o//4
    assert {(a, b) for a, b, _ in spectrum(10) if a*b == 9500} == {(475, 20), (500, 19)}


def model(h, singles, e, omitted=()):
    """The ordinary and exceptional sign rows in paired and single coordinates."""
    p = h-singles
    ordinary = [tuple(y for x in v[:p] for y in (x, x))+v[p:]
                for i, v in enumerate(cube(h)) if i not in omitted]
    exceptional = [(1, -1)*p+x for x in product((-1, 1), repeat=singles)]
    assert 1 <= e <= len(exceptional)
    return ordinary + exceptional[:e]


def transpose(rows):
    return list(zip(*rows, strict=True))


def projective(rows):
    return {tuple(v[0]*x for x in v) for v in rows}


def check_model(rows, rank):
    assert len(projective(rows)) == len(rows)
    assert len(projective(transpose(rows))) == len(rows[0])
    assert len(echelon(rows)) == rank


def closure(rows):
    """Every projective sign vector in the real span, from its pivot entries."""
    pivots = echelon(rows)
    den = lcm(*(v[i] for i, v in pivots.items()))
    basis = [tuple(x*(den//v[i]) for x in v) for i, v in pivots.items()]
    allowed = []
    for signs in cube(len(basis)):
        v = tuple(sum(x*y for x, y in zip(signs, col, strict=True)) for col in zip(*basis))
        if all(abs(x) == den for x in v):
            allowed.append(tuple(x//den for x in v))
    result = projective(allowed)
    assert projective(rows) <= result
    return result


def short_cuts(rows):
    """Project the coordinate axes modulo the column span. Find minimal cuts."""
    pivots = echelon(transpose(rows))
    free = [i for i in range(len(rows)) if i not in pivots]
    images = [primitive(tuple(pivots[i][j] if i in pivots else int(i == j) for j in free))
              for i in range(len(rows))]
    singles = {(i,) for i, v in enumerate(images) if not any(v)}
    pairs = {(i, j) for i, j in combinations(range(len(rows)), 2)
             if images[i] == images[j] and any(images[i])}
    return singles | pairs


def check_completions():
    joint = model(8, 1, 1)
    check_model(joint, 9)
    other_row, = closure(joint)-projective(joint)
    other_col, = closure(transpose(joint))-projective(transpose(joint))
    taller = joint+[other_row]
    wider = [v+(joint[0][-1]*x,) for v, x in zip(joint, other_col, strict=True)]
    assert projective(taller) == projective(model(8, 1, 2))
    assert projective(v[:-2]+v[-2:][::-1] for v in wider) == projective(model(8, 0, 1))
    for extension in (taller, wider):
        check_model(extension, 9)
        for rows in (extension, transpose(extension)):
            assert closure(rows) == projective(rows)
    # Both missing types at once force another dimension for either corner.
    for corner in (-1, 1):
        assert len(echelon(wider+[other_row+(corner,)])) == 10
    print("129x15: unique missing row and column, maximal 130x15 and 129x16, both corners rank 10")


def check_examples():
    for h in range(5, 9):
        o = 2**(h-1)
        for a, b, e in spectrum(h):
            rows = model(h, 2*h-b, e, range(o-a+e))
            check_model(rows, h+1)
            assert short_cuts(rows) == {tuple(range(a-e, a))}
            assert len(echelon(rows[:-e])) == h
            assert len(projective(transpose(rows[:-e]))) == h
        for s in {0, 1, 2, h-2}:
            full = model(h, s, 2**s)
            check_model(full, h+1)
            for side in (full, transpose(full)):
                assert closure(side) == projective(side)
    # Equal dimensions and product need not give equivalent restrictions.
    def invariant(rows):
        return Counter(abs(sum(i*j for i, j in zip(x, y, strict=True)))
                       for x, y in combinations(rows, 2))
    assert invariant(model(7, 0, 1, (0, 1))) != invariant(model(7, 0, 1, (0, 3)))
    # Discarding the single exceptional row preserves a large product but duplicates columns.
    ordinary = model(7, 0, 1)[:-1]
    assert len(ordinary)*14 > limits(7)[0] and len(projective(transpose(ordinary))) == 7
    assert len(echelon(ordinary)) == 7
    # The same product can occur at different sizes. The two-single example hits D2.
    for a, b, e in ((475, 20, 1), (500, 19, 1), (516, 18, 4)):
        rows = model(10, 20-b, e, range(512-a+e))
        check_model(rows, 11)
        assert len(rows)*len(rows[0]) == (9500 if e == 1 else limits(10)[1])
    check_completions()


def orbit_count(rows):
    """Count a signed-permutation orbit by brute force on the column group."""
    a, b = len(rows), len(rows[0])
    codes = [tuple(i for i, x in enumerate(v) if x < 0) for v in rows]
    bits = tuple(1 << i for i in range(b))
    targets = {sum(bits[i] for i in v) for v in codes}
    allowed = targets | {x ^ (2**b-1) for x in targets}
    assert len(allowed) == 2*a
    stabilizer = 0
    for order in permutations(bits):
        first, *rest = [sum(order[i] for i in v) for v in codes]
        # A signed image of the first row fixes all column signs.
        for y in targets:
            signs = y ^ first
            if all(x ^ signs in allowed for x in rest):
                stabilizer += 2
    numerator = factorial(a)*factorial(b)*2**(a+b)
    assert numerator % stabilizer == 0
    return numerator//stabilizer


def check_orbits():
    for b, e in ((8, 1), (7, 1), (7, 2)):
        for missing in ((), (0,)):
            rows = model(4, 8-b, e, missing)
            assert orbit_count(rows) == coefficient(4, len(rows), b, e)
    # Two omissions on the projective 4-cube have distance one or two.
    pair = sum(orbit_count(model(4, 0, 1, (0, i))) for i in (1, 3))
    assert pair == coefficient(4, 7, 8, 1)
    # With only two paired coordinates, three choices of the special pair coincide.
    small = model(3, 1, 2)
    assert len(short_cuts(small)) == 3
    assert 3*orbit_count(small) == coefficient(3, 6, 5, 2)
    print("Nine signed column stabilizers checked, including the threefold overcount at rank 4")


@cache
def assignments(m, a):
    """Signed partitions with each first occurrence positively oriented."""
    if a == 0 or m < a:
        return int(m == a == 0)
    return assignments(m-1, a-1)+2*a*assignments(m-1, a)


def full_six():
    """Invertible sign squares. Distinguish the first two and the last row."""
    points = cube(6)
    first, total = (1,)*6, 0
    for distance, choices in enumerate((6, 15, 10), 1):
        second = (1,)*(6-distance)+(-1,)*distance
        rest = [x for x in points if x not in (first, second)]
        for middle in combinations(rest, 3):
            pivots = echelon((first, second, *middle))
            if len(pivots) == 5:
                j, = set(range(6))-pivots.keys()
                den = lcm(*(v[i] for i, v in pivots.items()))
                normal = [den if i == j else -den*pivots[i][j]//pivots[i][i] for i in range(6)]
                total += choices*sum(bool(sum(x*y for x, y in zip(v, normal, strict=True)))
                                     for v in points)
    return 32*total*factorial(3)*2**6


@cache
def reduced_total(a, b):
    """Invert the column partitions of all ordered, projectively distinct rows."""
    return 2**a*perm(2**(b-1), a)-sum(assignments(b, j)*reduced_total(a, j) for j in range(1, b))


def small_populations(censuses):
    """Enumerate every projective row subset at widths one through five."""
    reduced = {}
    for n in range(1, 6):
        points = cube(n)
        columns = [sum(1 << i for i, v in enumerate(points) if v[j] < 0) for j in range(n)]
        raw = Counter()

        def visit(start, mask, basis):
            if mask:
                b = len({min(c & mask, ~c & mask) for c in columns})
                a = mask.bit_count()
                raw[len(basis), a, b] += factorial(a)*2**a
            for i in range(start, len(points)):
                row = points[i]
                for j, u in basis:
                    row = eliminate(row, u, j)
                new = basis
                if any(row):
                    j = next(k for k, x in enumerate(row) if x)
                    new = basis + ((j, row),)
                visit(i+1, mask | (1 << i), new)

        visit(0, 0, ())
        for key, count in raw.items():
            if key[2] == n:
                reduced[key] = count
            assert count == reduced[key]*assignments(n, key[2])
        for m in (n, n+1, 2*n):
            assert sum(w*assignments(m, a) for (_, a, _), w in raw.items()) == 2**(m*n)
        assert raw[n, n, n] == (2, 8, 192, 22272, 11550720)[n-1]
    for r in (4, 5):
        for (a, b, _, _), w in censuses[r].items():
            if a >= 6 and b == 6:
                reduced[r, a, 6] = reduced.get((r, a, 6), 0)+w
    reduced[6, 6, 6] = full_six()
    reduced[5, 6, 6] = reduced_total(6, 6)-reduced.get((4, 6, 6), 0)-reduced[6, 6, 6]
    for a in range(7, 33):
        reduced[6, a, 6] = reduced_total(a, 6)-sum(reduced.get((r, a, 6), 0) for r in (4, 5))
        if a >= 16:
            assert reduced[6, a, 6] == (comb(32, a)-30*int(a == 16))*factorial(a)*2**a
    reduced.update({(r, b, a): v for (r, a, b), v in reduced.items()})
    assert all(v > 0 for v in reduced.values())
    for m in (5, 6, 10, 32, 35):
        assert sum(w*assignments(m, a)*assignments(6, b)
                   for (_, a, b), w in reduced.items()) == 2**(6*m)
    print(f"Finite rank fixtures through width 6, invertible 6x6 count={reduced[6, 6, 6]}")
    return reduced


def main():
    if not __debug__:
        raise RuntimeError("These checks require Python assertions")
    arithmetic()
    censuses = {r: census(r) for r in range(4, 10)}
    for r in range(6, 10):
        check_spectrum(r, censuses[r])
    below_cutoff(censuses)
    check_examples()
    check_orbits()
    small_populations(censuses)
    print("All spectrum checks passed.")


if __name__ == "__main__":
    main()
