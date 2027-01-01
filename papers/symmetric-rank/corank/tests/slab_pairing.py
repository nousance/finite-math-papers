"""Additional finite and numerical controls for fixed corank, sections 5 and 8.

The congruence control searches directly for covering subgroups without
factoring the quadratic. The Fourier control integrates the continuous
variables on the sampling side by completing squares. It then compares the
two rapidly decreasing truncated sums at high precision.
"""
from collections import Counter
from itertools import product

import mpmath as mp

if not __debug__:
    raise RuntimeError("Run with assertions enabled")


def covers(p, j, i, h, a, b, c):
    """Diagonal blocks have coefficients a and c/p^(j-i) in their own scales."""
    assert 0 <= h < i <= j
    assert a % p or p == 2 and a % 4 == 2
    assert (i == j or not b) and c % p**(j-i) == 0
    q = p**(j-h)
    t = (j-h-int(p == 2) + 1)//2
    if not t:
        return 1
    z = p**t
    good = [
        (x, y) for x in range(p**j) for y in range(p**i)
        if (a*x*x + 2*b*x*y + c*y*y) % q == 0
    ]
    # Kernels of maps onto Z/(p^t). At least one coefficient is a unit.
    # Normalizing it to one avoids repeating unit multiples.
    rows = [(1, v) for v in range(z)] + [(v, 1) for v in range(0, z, p)]
    masks = {
        sum(1 << k for k, (x, y) in enumerate(good) if (u*x+v*y) % z == 0)
        for u, v in rows if u*p**j % z == 0 and v*p**i % z == 0
    }
    full = (1 << len(good)) - 1
    if full in masks:
        return 1
    assert any(x | y == full for x in masks for y in masks), (p, j, i, h, a, b, c)
    return 2


def local():
    counts = Counter()
    for p, maximum in [(2, 6), (3, 4), (5, 3), (7, 2)]:
        for j in range(1, maximum+1):
            for i in range(1, j+1):
                for h in range(i):
                    for c in (-1, 1, p+1, 2*p-1):
                        key = covers(p, j, i, h, 1, 0, c*p**(j-i))
                        counts["cyclic", key] += 1
                    if i == j and p == 2:
                        for b, c in product((1, 3), (0, 2, 4, 6)):
                            key = covers(2, j, j, h, 2, b, c)
                            counts["even", key] += 1
    assert counts["even", 2] and counts["cyclic", 2]
    return counts


def bilinear(x, y):
    return (x.T*y)[0]


def gaussian(x):
    return mp.exp(-mp.pi * bilinear(x, x))


def matrix_check(a, s, w, t, z, cutoff):
    # Lambda = a Z^2. B is the map denoted W* in the proof.
    b = w.T
    r = (s**-1).T * (s**-1)
    d = b.T*r*b + t*t*mp.eye(b.cols)
    q = d**-1
    numerator = mp.mpf(0)
    mass = mp.mpf(0)
    transformed = mp.mpf(0)
    total = mp.mpf(0)
    dual = (a**-1).T
    z_factor = mp.exp(-mp.pi * bilinear(b.T*z, q*b.T*z))
    for i, j in product(range(-cutoff, cutoff+1), repeat=2):
        seed = mp.matrix([i, j])
        v = dual*seed
        centre = -q*b.T*r*v
        y = v + b*centre
        m = gaussian((s**-1)*y) * gaussian(t*centre)
        numerator += m * mp.cos(2*mp.pi*bilinear(y, z)) * z_factor
        mass += m

        lam = a*seed
        penalty = gaussian(w*lam/t)
        transformed += gaussian(s*(lam-z)) * penalty
        total += gaussian(s*lam) * penalty
    return numerator/mass, transformed/total


def poisson():
    with mp.workdps(88):
        rows = []
        a = mp.matrix([[1, '0.4'], [0, '1.25']])
        s = mp.matrix([['1.25', '-0.15'], ['-0.15', '0.8']])
        for w in [
            mp.zeros(2, 2),
            mp.matrix([[2, 1], [0, 0]]),
            mp.matrix([['2.2', '-0.4'], ['1.2', '0.8']]),
        ]:
            for z in [mp.matrix(['0.29', '1.1']), mp.matrix(['-1.8', '0.2'])]:
                near = matrix_check(a, s, w, mp.mpf('1.7'), z, 16)
                far = matrix_check(a, s, w, mp.mpf('1.7'), z, 23)
                assert 0 < far[1] < 1
                assert abs(far[0]-far[1]) < mp.mpf('1e-74')
                assert max(abs(v-w) for v, w in zip(near, far, strict=True)) < mp.mpf('1e-38')
                rows.append(mp.nstr(far[0], 15))
        assert len(set(rows)) == 6
        return rows


if __name__ == "__main__":
    print(dict(local()))
    print("Sample-side and graph-side numerical agreement", poisson())
