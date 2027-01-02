"""Unmark the basis and recover every ordered, capacity-refined 0-1 count."""

from collections import Counter, defaultdict
from fractions import Fraction
from math import comb, factorial, gcd, lcm
from pathlib import Path
import sys


def unmark(histogram, r):
    result = {}
    for (a, b, c), data in histogram.items():
        total = sum(Fraction(weight, bases) for bases, weight in data.items())
        v = factorial(a)*factorial(b)*total/(2**(r-1)*factorial(r))
        assert v.denominator == 1 and v > 0
        result[a, b, c] = v.numerator
    return Counter(result)


def recover(path, r):
    # For k rows and available column count q, the record holds N_j(Q)
    # and the orbit-weighted sum of N_i(P) over all sets with this profile.
    direct, moments = defaultdict(Counter), defaultdict(Counter)
    seen = set()
    for line in path.read_text().splitlines():
        rank, k, q, *record = map(int, line.split())
        assert rank == r and r <= k <= q <= 2**(r-1)
        tests, points = record[:q-r+1], record[q-r+1:]
        assert len(points) == k-r+1 and tests[-1] == 1 and min(record) > 0
        assert (k, tuple(tests)) not in seen
        seen.add((k, tuple(tests)))
        for j, count in enumerate(tests, r):
            direct[k, j, q][tests[0]] += count*points[-1]
            if j >= k:
                for i, weight in enumerate(points, r):
                    moments[j, i, k][tests[0]] += count*weight

    joint, sums = unmark(direct, r), unmark(moments, r)
    # Adding k-b extra unordered, unused projective columns gives a binomial
    # moment in q-b. For k=a check the moment against the direct census.
    # For k<a invert downwards to recover the missing capacity cells.
    n = 2**(r-1)
    for a in range(r, n+1):
        for b in range(r, a+1):
            for k in range(a, b-1, -1):
                larger = sum(comb(q-b, k-b)*joint[a, b, q] for q in range(k+1, n+1))
                value = sums[a, b, k]-larger
                if k == a:
                    assert value == joint[a, b, a]
                else:
                    assert value >= 0
                    if value:
                        joint[a, b, k] = value

    coeffs = Counter()
    for (a, b, q), value in joint.items():
        assert r <= b <= q and value > 0
        assert value % factorial(a-1) == value % factorial(b-1) == 0
        coeffs[r-1, a-1, b-1] += value
    for (d, i, j), value in coeffs.items():
        assert coeffs[d, j, i] == value
    print(f"0-1 real rank {r-1}: {len(coeffs)} ordered counts, {len(joint)} capacity counts")
    return coeffs, joint


def render(table):
    return ''.join(' '.join(map(str, (*k, table[k])))+'\n' for k in sorted(table))


def stirling(top, width):
    row = [1]+[0]*width
    for _ in range(top+1):
        row = [0]+[row[j-1]+j*row[j] for j in range(1, width+1)]
        yield row[1:]


def diagonal(coeffs, path):
    # Inclusion-exclusion on both ordered block assignments.
    den = lcm(*(Fraction(v, factorial(i)*factorial(j)).denominator for (i,j), v in coeffs.items()))
    terms = Counter()
    for (i,j), v in coeffs.items():
        scale = factorial(i)*factorial(j)
        assert v*den % scale == 0
        for x in range(i+1):
            for y in range(j+1):
                terms[(x+1)*(y+1)] += (-1)**(i+j-x-y)*comb(i,x)*comb(j,y)*(v*den//scale)
    common = gcd(den, *terms.values())
    den //= common
    terms = {p: v//common for p, v in sorted(terms.items(), reverse=True) if v}
    top = max(i for i,j in coeffs)
    sample = {}
    for m, s in enumerate(stirling(len(terms)+1, top+1)):
        value = sum(v*s[i]*s[j] for (i,j), v in coeffs.items())
        assert value*den == sum(v*p**m for p,v in terms.items())
        if 6 <= m <= 10:
            sample[m] = value
    print(f"Square sequence: {len(terms)} nonzero bases, least denominator {den}")
    print("Square counts", sample)
    path.write_text(f"denominator {den}\n"+''.join(f"{p} {v}\n" for p,v in terms.items()))


def whitney(joint, root):
    weights = defaultdict(Counter)
    for (a, b, q), number in joint.items():
        count = number//factorial(b-1)
        weights[a][0] += (-1)**(b-7)*count
        if q == b:
            weights[a][1] += count
    assert set(weights) == set(range(7, 65))
    powers = defaultdict(Counter)
    for a, pair in weights.items():
        for i in (0, 1):
            assert pair[i] > 0
            c = Fraction(pair[i], factorial(a-1))
            for x in range(1, a+1):
                powers[x][i] += c*comb(a-1, x-1)*(-1)**(a-x)
    bases = sorted((x for x, p in powers.items() if p[0] or p[1]), reverse=True)
    for n, row in enumerate(stirling(128, 64)):
        for i in (0, 1):
            assert sum(row[a-1]*v[i] for a, v in weights.items()) == sum(
                powers[x][i]*x**n for x in bases)
    (root/"whitney6.txt").write_text(''.join(
        f"{a} {weights[a][0]} {weights[a][1]}\n" for a in sorted(weights)))
    (root/"powers6.txt").write_text(''.join(
        f"{x} {powers[x][0]} {powers[x][1]}\n" for x in bases))
    print(f"Whitney bases: {[sum(p[i] != 0 for p in powers.values()) for i in (0, 1)]}")


def main(root):
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    values = {(0,0,0): 1}
    for r in range(2,8):
        current, joint = recover(root/f"profiles{r}", r)
        values.update(current)
        (root/f"joint{r}.txt").write_text(render(joint))
    (root/"lower.txt").write_text(render({k:v for k,v in values.items() if k[0] < 6}))
    (root/"dual6.txt").write_text(render(current))
    stir = list(stirling(64, 64))
    for m in range(7):
        for n in range(65):
            assert sum(v*stir[m][i]*stir[n][j] for (d,i,j), v in values.items()) == 2**(m*n)
    diagonal({(i,j):v for (d,i,j), v in current.items()}, root/"power6.txt")
    whitney(joint, root)


if __name__ == "__main__":
    main(Path(sys.argv[1]))
