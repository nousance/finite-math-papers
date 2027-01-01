"""Small exact controls for the fixed-loss formula, with integer masses.

Only the finite combinatorial identities are assertions. No small matrix is
assumed to lie in an asymptotic regime. Run with python -m tests.fixed_corank.
"""
from collections import Counter
from itertools import combinations, combinations_with_replacement, product
from math import comb, prod

from .switching import rank


def patterns(n, scalars):
    for d in range(1, n):
        for positions in combinations(range(n), d):
            yield d, positions, ()
        for positions in combinations(range(n), d + 1):
            for ratios in product(scalars, repeat=d):
                yield d, positions, (1, *ratios)


def realised(matrix, spec):
    _, positions, ratios = spec
    if not ratios:
        return all(not any(matrix[i]) for i in positions)
    row = matrix[positions[0]]
    return all(
        all(x == a*y for x, y in zip(matrix[i], row, strict=True))
        for i, a in zip(positions[1:], ratios[1:], strict=True)
    )


def prediction(n, spec, weights, diagonal):
    d, positions, ratios = spec
    total = sum(weights.values())
    free = diagonal is None
    exposed = comb(n + int(free), 2) - comb(n - len(positions) + int(free), 2)
    if not ratios:
        if not free and any(diagonal[i] for i in positions):
            return 0
        count = weights.get(0, 0)**(n*d - comb(d + int(not free), 2))
    else:
        r = d + 1
        external = sum(w**r for w in weights.values())**(n-r)
        if free:
            corner = sum(w**comb(r+1, 2) for w in weights.values())
        else:
            c = diagonal[positions[0]]
            if any(diagonal[i] != a*a*c for i, a in zip(positions, ratios, strict=True)):
                return 0
            corner = weights.get(c, 0)**comb(r, 2)
        count = external * corner
    return count * total**(comb(n + int(free), 2) - exposed)


def full_enum(n, weights, scalars, diagonal=None):
    # The small Gaussian integer tests below have order at most three.
    # Division-free elimination keeps both components integral. With entries
    # of modulus at most 2, magnitudes after two steps are at most 128.
    assert n <= 3 or all(isinstance(a, int) for a in weights)
    assert all(abs(x) <= 2 and int(x.real) == x.real and int(x.imag) == x.imag for x in weights)
    for a in scalars:
        assert {a*x: w for x, w in weights.items()} == weights
    assert len(set(scalars)) == len(scalars)
    specs = tuple(patterns(n, scalars))
    counts = Counter()
    positions = tuple(
        combinations_with_replacement(range(n), 2) if diagonal is None else combinations(range(n), 2)
    )
    matrix = [[0]*n for _ in range(n)]
    if diagonal is not None:
        for i, v in enumerate(diagonal):
            matrix[i][i] = v
    mass = 0
    overlaps = 0
    for values in product(weights, repeat=len(positions)):
        for (i, j), x in zip(positions, values, strict=True):
            matrix[i][j] = matrix[j][i] = x
        w = prod(weights[x] for x in values)
        mass += w
        deficit = n - rank(matrix, None)
        multiplicity = Counter()
        for spec in specs:
            if realised(matrix, spec):
                counts[spec] += w
                multiplicity[spec[0]] += 1
        for d, m in multiplicity.items():
            assert deficit >= d + (m > 1)
            overlaps += m > 1
    assert mass == sum(weights.values())**len(positions)
    for spec in specs:
        assert counts[spec] == prediction(n, spec, weights, diagonal), spec
    return Counter(words=len(weights)**len(positions), patterns=len(specs), overlaps=overlaps)


def sparse(weights, group, variables, bound):
    """Test arbitrary overlapping real forms, including terms outside the support."""
    assert len(set(weights.values())) > 1
    inputs = [(z, prod(weights[x] for x in z)) for z in product(weights, repeat=variables)]
    forms = tuple(product(range(-bound, bound+1), repeat=variables))
    tables = {
        f: tuple(weights.get(sum(u*v for u, v in zip(f, z, strict=True)), 0) for z, _ in inputs)
        for f in forms
    }
    base = sum(weights.values())
    stats = Counter()
    for k in range(1, 4):
        upper = max(base * weights.get(0, 0)**k, sum(w**(k+1) for w in weights.values()))
        for fs in combinations_with_replacement(forms, k):
            exact = sum(
                w * prod(tables[f][i] for f in fs)
                for i, (_, w) in enumerate(inputs)
            )
            assert exact <= upper * base**(variables-1)
            stats["systems"] += 1
            if exact == upper * base**(variables-1):
                stats["extremizers"] += 1
                if any(any(f) for f in fs):
                    active = {j for f in fs for j, x in enumerate(f) if x}
                    assert len(active) == 1
                    j, = active
                    assert all(f[j] in group for f in fs)
    return stats


def main():
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    total = Counter()
    signed = {-1: 1, 0: 3, 1: 1}
    complex_law = {1: 2, 1j: 2, -1: 2, -1j: 2, 0: 1}
    groups = ((1, -1), (1, 1j, -1, -1j))
    for n, weights, scalars in [
        (4, {0: 2, 1: 1}, (1,)),
        (5, {1: 3, -1: 2}, (1,)),
        (3, signed, groups[0]),
        (3, complex_law, groups[1]),
        (3, {1: 2, 2: 1}, (1,)),
    ]:
        total += full_enum(n, weights, scalars)
    for n, weights, scalars, pool in [
        (4, signed, groups[0], (-1, 0, 1, 2)),
        (3, complex_law, groups[1], (1, 1j, -1, -1j, 0, 2)),
    ]:
        for diagonal in combinations_with_replacement(pool, n):
            total += full_enum(n, weights, scalars, diagonal)
    for weights, group in [
        (signed, groups[0]),
        ({-1: 3, 0: 1, 1: 3}, groups[0]),
        ({-1: 1, 1: 1, 2: 2}, (1,)),
        ({-1: 2, 1: 2, 2: 1}, (1,)),
        ({1: 3, 2: 1}, (1,)),
        ({0: 1, 1: 2}, (1,)),
    ]:
        total += sparse(weights, group, 2, 2)
    assert all(total[k] > 0 for k in ["overlaps", "extremizers"])
    print(dict(total))


if __name__ == "__main__":
    main()
