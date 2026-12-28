"""How many groups tell two typical mixtures apart? m = 3 slots, blocks of b = 2, h = 1 or 2 types (Table 3).

Random pairs of mixtures: types uniform on the simplex, weights uniform, fixed seed. The number of
groups is measured by 1/H^2, where H^2 = 1 - sum sqrt(PQ) for the laws P, Q of the report of one
group. Changing block: each of the three pairs of slots with probability 1/3, so H^2 is the mean over
the blocks. Fixed block: always the first two slots. Floating point.
"""
from math import factorial, prod

import numpy as np

SEED, PAIRS = 20261225, 4000
BLOCKS = [(0, 1), (0, 2), (1, 2)]


def reports(n):
    """The count vectors, their multinomial coefficients, and for each block the number of the report of each."""
    vectors = [(a, c, n - a - c) for a in range(n, -1, -1) for c in range(n - a, -1, -1)]
    labels = []
    for B in BLOCKS:
        seen = {}
        labels.append([seen.setdefault((tuple(v[i] for i in range(3) if i not in B), tuple(sorted(v[i] for i in B))),
                                       len(seen)) for v in vectors])
    return np.array(vectors), np.array([factorial(n) // prod(map(factorial, v)) for v in vectors], float), labels


def law(vectors, coefficients, types, weights):
    return coefficients * (np.prod(types[None, :, :] ** vectors[:, None, :], axis=2) @ weights)


def hellinger(P, Q):
    return 0.5 * ((np.sqrt(P) - np.sqrt(Q)) ** 2).sum()


for h, sizes in ((1, (1, 2, 5, 10)), (2, (3, 6, 10, 20))):
    for n in sizes:
        rng, (vectors, coefficients, labels), rows = np.random.default_rng(SEED), reports(n), []
        for _ in range(PAIRS):
            p, q = rng.dirichlet(np.ones(3), h), rng.dirichlet(np.ones(3), h)
            u, v = rng.dirichlet(np.ones(h)), rng.dirichlet(np.ones(h))
            P, Q = law(vectors, coefficients, p, u), law(vectors, coefficients, q, v)
            kept = hellinger(P, Q)
            lost = [hellinger(np.bincount(l, P), np.bincount(l, Q)) for l in labels]
            rows.append((kept / np.mean(lost), kept / lost[0]))
        changing, fixed = (np.percentile(column, [50, 95]) for column in np.array(rows).T)
        print(f"h={h} n={n:2d}   groups needed, compared with labels kept:   changing block  median {changing[0]:6.3f}"
              f"  95 % quantile {changing[1]:7.3f}   fixed block  median {fixed[0]:6.3f}  95 % quantile {fixed[1]:7.3f}")
