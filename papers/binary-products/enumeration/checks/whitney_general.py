"""Dense Whitney expansions and independent check against the exact census."""
from collections import defaultdict
from fractions import Fraction
from math import comb, factorial
from pathlib import Path
import sys


def weights(d, coefficients, extras):
    """Weighted sums over marked roots, divided by the number of bases."""
    if extras is not None and len(coefficients)-1 != extras:
        return (0, 0)
    r = d+1
    w = sum((-1)**k * (r+k)*c for k, c in enumerate(coefficients))
    return (Fraction(w, coefficients[0]), Fraction(r+len(coefficients)-1, coefficients[0]))


def dense(d, extras=None):
    def evaluate(p):
        return weights(d, p, extras)

    r = d+1
    result = defaultdict(lambda: [Fraction(), Fraction()])

    def add(mass, multiplicity, terms):
        if multiplicity:
            for k in (0, 1):
                result[mass][k] += multiplicity * mass * sum(
                    sign*v[k] for sign, v in terms
                ) / factorial(r)

    base = evaluate([1])
    add(Fraction(1), 1, [(1, base)])
    singles = {s: evaluate([s+1, 1]) for s in (3, 5, 7)}
    for s, v in singles.items():
        multiplicity = 2**(s-1) * comb(r,s)
        mass = Fraction(comb(s,(s-1)//2), 2**(s-1))
        add(mass, multiplicity, [(1, v), (-1, base)])

    special = Fraction(9, 16)
    for m, p, other in [
        (160*comb(r,6), [16,8,1], 3),
        (240*comb(r,5), [15,7,1], 3),
        (160*comb(r,5), [15,7,1], 5),
    ]:
        add(special, m, [(1, evaluate(p)), (-1, singles[3]), (-1, singles[other]), (1, base)])

    stars = [base, singles[3]]
    for t in range(2, r-1):
        p = [2**j*comb(t+1,j) for j in range(t, -1, -1)]
        stars.append(evaluate(p))
        add(Fraction(1,2)+Fraction(1,2**(t+1)), 2**(t+1)*comb(r,2)*comb(r-2,t), [
            ((-1)**(t-k)*comb(t,k), stars[k]) for k in range(t+1)
        ])
    return {m: v for m, v in result.items() if any(v)}


def check(d, filename):
    data = [tuple(map(int, line.split())) for line in filename.read_text().splitlines()]
    exact = {}
    for x in range(2**(d-1)+1, 2**d+1):
        values = [
            sum(Fraction((-1)**(a-x)*v[k], factorial(x-1)*factorial(a-x))
                for a, *v in data if a >= x)
            for k in (0,1)
        ]
        if any(values):
            exact[Fraction(x, 2**d)] = values
    assert exact == dense(d), (exact,dense(d))
    joint = (filename.parent / f"joint{d+1}.txt").read_text().splitlines()
    by_capacity = defaultdict(lambda: defaultdict(lambda: [0,0]))
    for line in joint:
        a, b, q, c = map(int, line.split())
        v = by_capacity[q-d-1][a]
        c, rem = divmod(c, factorial(b-1))
        assert not rem
        v[0] += (-1)**(b-d-1)*c
        if b == q:
            v[1] += c
    for t, entries in by_capacity.items():
        expected = dense(d, t)
        for x in range(2**(d-1)+1, 2**d+1):
            values = [
                sum(Fraction((-1)**(a-x)*v[k], factorial(x-1)*factorial(a-x))
                    for a, v in entries.items() if a >= x)
                for k in (0,1)
            ]
            assert values == expected.get(Fraction(x, 2**d), [0,0])
    print(f"Rank {d}: all {len(exact)} dense bases agree for both kinds and all capacities.")


def closed(d):
    def fall(j):
        return comb(d,j)*factorial(j)

    terms = {
        Fraction(1): (1,1),
        Fraction(3,4): (-fall(2)*(d+2)/Fraction(8), -fall(2)*(3*d+2)/Fraction(8)),
        Fraction(5,8): (fall(3)*(-2*d*d+17*d+57)/Fraction(144),
                        fall(3)*(-10*d*d+127*d+69)/Fraction(144)),
        Fraction(9,16): (fall(4)*(d*d+12*d+24)/Fraction(128),
                         fall(4)*(9*d*d+66*d+40)/Fraction(128)),
        Fraction(35,64): (-fall(6)*(d+2)/Fraction(1152),
                          -fall(6)*(7*d+6)/Fraction(1152)),
    }
    for t in range(4,d):
        mass = Fraction(1,2)+Fraction(1,2**(t+1))
        z = (-1)**t*mass*d*comb(d-1,t)/ (t+1)
        terms[mass] = z*(d+t+1), z*(t+1+d*(2**(t+1)-1))
    return {m: [Fraction(x,factorial(d)) for x in v] for m,v in terms.items() if any(v)}


def crosscheck(d):
    data = dense(d)
    assert data == closed(d)
    f = factorial(d)
    w1, v1 = (f*x for x in data.get(Fraction(3,4), (0,0)))
    w2, v2 = (f*x for x in data.get(Fraction(5,8), (0,0)))
    w3, v3 = (f*x for x in data.get(Fraction(9,16), (0,0)))
    assert w1-v1 == Fraction(d**2*(d-1),4)
    assert w2-v2 == Fraction(d*(d-1)*(d-2)*(4*d*d-55*d-6),72)
    assert w3-v3-v1*(w1-v1) == Fraction(d*(d-1)*(2*d**4-9*d**3+99*d*d-122*d-48),64)
    if d <= 10:
        for t in range(1,d):
            terms = dense(d,t)
            m = Fraction(1,2)+Fraction(1,2**(t+1))
            assert max(terms) == m
            factor = m*d*comb(d-1,t)/(t+1)/(3 if t==1 else 1)/f
            assert terms[m] == [factor*(d*(2**(t+1)-1)+t+1), factor*(d+t+1)]


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Python assertions required")
    for d in range(1,40):
        crosscheck(d)
    print("Family sums and simplified coefficients agree through rank 39.")
    if len(sys.argv) == 2:
        for d in range(1,7):
            check(d, Path(sys.argv[1]) / f"whitney{d}.txt")
