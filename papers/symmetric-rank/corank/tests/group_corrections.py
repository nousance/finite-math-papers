"""Finite and limit checks for the exceptional-vertex sums.

The alphabet here is {0, 1/3, 1, 4/3}. Multiply every letter by three
and each probability by eight to keep the first three tests exact.
The last test evaluates full, finite two-dimensional size sums with
the crossing to the exterior set to one, as in the marking argument.
"""
from collections import Counter
from itertools import combinations, permutations, product
from math import comb, exp, factorial, fsum, lgamma, log, prod

from .group_law import compositions
from .switching import rank
from .weight_obstructions import dot


WEIGHTS = {0: 2, 1: 1, 3: 4, 4: 1}
WITNESSES = tuple(sorted(set(permutations((-1, 2, 2)))))


def basis(g):
    return tuple(tuple(3*int(i == j) for j in range(g)) for i in range(g))


def corner(cols):
    return tuple(tuple((9-dot(x, y))//3 for y in cols) for x in cols)


def multiplicities():
    """Multiple marks and group orders must cancel with the exact factor 3!."""
    presentations = Counter()
    vertices = tuple(range(10))
    vectors = basis(3)
    for first in combinations(vertices, 4):
        others = sorted(set(vertices)-set(first))
        for second in combinations(others, 3):
            groups = first, second, tuple(sorted(set(others)-set(second)))
            cols = [vectors[next(i for i, row in enumerate(groups) if v in row)]
                    for v in vertices]
            for mark, label in product(first, WITNESSES):
                cols[mark] = label
                # A key is the entire upper triangle of the changed matrix.
                key = bytes((9-dot(cols[u], cols[v]))//3 for u, v in combinations(vertices, 2))
                presentations[key] += 1
                cols[mark] = vectors[0]
    expected = factorial(10)*3//(factorial(3)**3*factorial(3))
    assert len(presentations) == expected == 8400
    assert set(presentations.values()) == {factorial(3)}
    print("Marked presentations and distinct matrices", presentations.total(), expected)


def row_test():
    """Enumerate outside words and compare them with the forced contacts."""
    counts = Counter()
    representatives = basis(3)
    for t in (1, 2, 3):
        sizes = (t+1, t+2, t+1)
        repeated = tuple(x for x, m in zip(representatives, sizes, strict=True) for _ in range(m))
        for extra in product(WITNESSES, repeat=t):
            cols = repeated+extra
            inside = corner(cols)
            classes = Counter(inside)
            assert sorted(classes.values(), reverse=True)[:3] == sorted(sizes, reverse=True)
            assert len(classes) == 3+len(set(extra))
            assert rank(inside, None) == 3
            brute = predicted = 0
            for y in product(WEIGHTS, repeat=3):
                main = tuple(z for z, m in zip(y, sizes, strict=True) for _ in range(m))
                requests = tuple(dot(label, y) for label in extra)
                weight = prod(WEIGHTS[z] for z in main)
                expected = weight*prod(WEIGHTS.get(z//3, 0) if z % 3 == 0 else 0
                                       for z in requests)
                predicted += expected
                # Independently accept a word iff adjoining it to the corner
                # does not increase rank. The three representatives determine
                # this test on a smaller matrix with three old rows and one
                # new row, all restricted to representatives and exceptions.
                base = corner(representatives+extra)
                small = [list(row) for row in base[:3]]
                small.append(list(y)+[0]*t)
                accepted = 0
                for letter in product(WEIGHTS, repeat=t):
                    small[-1][3:] = letter
                    if rank(small, None) == 3:
                        accepted += weight*prod(WEIGHTS[z] for z in letter)
                        counts["valid"] += 1
                    counts["words"] += 1
                assert accepted == expected
                brute += accepted
            assert predicted == brute and predicted >= 4**len(cols)
            counts["configurations"] += 1
    print("Row check", dict(counts))


def exact_ratio():
    """Check the two formulas before any lattice or factorial approximation.

    Remove the common power of p and use the fact that all remaining
    probabilities in this example are inverse powers of two.
    """
    checks = 0
    for g in (3, 4):
        forms = sorted(set(permutations((-1, 2, 2)+(0,)*(g-3))))
        for s in range(2*g+1, 2*g+11):
            power = comb(s, 2)*2
            direct = marked = 0
            for losses in compositions(s-g-1, g):
                groups = tuple(k+1 for k in losses)
                count = factorial(s)//prod(factorial(k) for k in groups)
                within = sum(comb(k, 2) for k in groups)
                for label in forms:
                    # One specified exceptional vertex, the remaining s-1 ordinary.
                    cost = within+2*sum(k for k, z in zip(groups, label, strict=True) if z)
                    direct += count << (power-cost)
            for losses in compositions(s-g, g):
                groups = tuple(k+1 for k in losses)
                if groups[0] < 3:
                    continue
                count = groups[0]*factorial(s)//prod(factorial(k) for k in groups)
                within = sum(comb(k, 2) for k in groups)
                for label in forms:
                    # Compute the exponential tilt in units of log 2 divided by g.
                    scaled = 5*(s-g)+2*g*sum(z != 0 for z in label[1:])
                    scaled -= g*groups[0]-s
                    scaled += 2*sum(g*k-s for k, z in zip(groups, label, strict=True) if z)
                    assert scaled % g == 0
                    marked += count << (power-within-scaled//g)
            assert direct == marked and direct % factorial(g) == 0 and direct > 0
            checks += 1
    print("Equal exact tilted and direct sums", checks)


def log_sum(s, minimum=2):
    """Log of the full sum over three ordinary classes of total size s."""
    logs = [-log(2)*comb(i, 2)-lgamma(i+1) for i in range(s+1)]
    q, r = divmod(s, 3)
    centre = (3-r)*logs[q]+r*logs[q+1]
    mass = fsum(exp(logs[i]+logs[j]+logs[s-i-j]-centre)
                for i in range(minimum, s-2*minimum+1)
                for j in range(minimum, s-i-minimum+1))
    return centre+log(mass)


def limit(residue, radius):
    def theta(tilt):
        terms = []
        for i, j in product(range(-radius, radius+1), repeat=2):
            y = i-residue/3, j-residue/3, residue-i-j-residue/3
            terms.append(2**(tilt*y[0]-sum(v*v for v in y)/2))
        return fsum(terms)
    return 3/16*theta(1)/theta(0)


def theta(residue):
    mean = (residue % 3)/3
    return fsum(2**(-((i-mean)**2+(j-mean)**2+(2*mean-i-j)**2)/2)
                for i, j in product(range(-20, 21), repeat=2))


def more_terms():
    """Check the coefficients with repeated and orthogonal exceptions.

    In this example, a pair of exceptional vectors has relative weight
    one half if equal and one otherwise. Check that by their entries.
    """
    for t in range(1, 4):
        pair_weights = []
        for labels in product(WITNESSES, repeat=t):
            pairs = combinations(range(t), 2)
            matrix = corner(labels)
            weight = prod(WEIGHTS[matrix[i][j]]/WEIGHTS[3] for i, j in pairs)
            assert weight == 2**(-sum(comb(k, 2) for k in Counter(labels).values()))
            pair_weights.append(weight)
        total = fsum(pair_weights)/factorial(t)
        for r in range(3):
            predicted = total*2**(-(11*t/2)*(1-t/3))*theta(r-t)/theta(r)
            if t == 1:
                assert abs(predicted-limit(r, 20)) < 1e-13
                continue
            errors = []
            for d in (30+r, 120+r, 480+r, 960+r):
                s = d+3
                log_ratio = (log(total) - 2*t*(s-t)*log(2)
                             + log_sum(s-t, t+1) - log_sum(s))
                a = d/3
                ratio = exp(log_ratio + t*(log(32)*a - log(a)))
                errors.append(abs(ratio/predicted-1))
            print("Correction", t, "residue", r, "relative errors",
                  *(f"{v:.8f}" for v in errors))
            assert all(b < a for a, b in zip(errors, errors[1:]))
            assert errors[-1] < 0.025


def asymptotic():
    for r in range(3):
        predicted = limit(r, 20)
        assert abs(predicted-limit(r, 30)) < 1e-13
        values = []
        for d in (30+r, 120+r, 480+r, 1920+r):
            s = d+3
            excess_log = log(3)-log(4)*(s-1)+log_sum(s-1)-log_sum(s)
            a = d/3
            values.append(exp(excess_log + log(32)*a - log(a)))
        errors = [abs(v/predicted-1) for v in values]
        assert all(b < a for a, b in zip(errors, errors[1:]))
        assert errors[-1] < 0.005
        print(f"d mod 3 = {r}, normalised ratios", *(f"{x:.9f}" for x in values),
              f"predicted limit {predicted:.9f}")


if __name__ == "__main__":
    multiplicities()
    row_test()
    exact_ratio()
    asymptotic()
    more_terms()
