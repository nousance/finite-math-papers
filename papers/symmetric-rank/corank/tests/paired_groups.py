"""Finite controls for orthogonal reduction. Run with assertions enabled."""
from collections import Counter, defaultdict
from itertools import combinations_with_replacement, product
from math import comb, prod

from .switching import rank


def log_power(n, p):
    assert n > 0
    t = 0
    while n > 1:
        n, r = divmod(n, p)
        assert r == 0
        t += 1
    return t


def add(x, y, mods):
    return tuple((u + v) % m for u, v, m in zip(x, y, mods, strict=True))


def multiple(x, a, mods):
    return tuple(u * a % m for u, m in zip(x, mods, strict=True))


def span(generators, mods):
    space = {tuple(0 for _ in mods)}
    for x in generators:
        if x not in space:
            space = {
                add(y, multiple(x, a, mods), mods)
                for y in space for a in range(max(mods))
            }
    return space


def heights(group, subgroup, mods, p, length):
    """Count the torsion of group/subgroup directly."""
    prefix = [0]
    for t in range(1, length + 1):
        size = sum(multiple(x, p**t, mods) in subgroup for x in group)
        assert size % len(subgroup) == 0
        prefix.append(log_power(size // len(subgroup), p))
    return [b - a for a, b in zip(prefix, prefix[1:])]


def example(p, exponents, kind):
    mods = tuple(p**b for b in exponents)
    denominator = max(mods)
    labels = list(product(*(range(m) for m in mods)))
    ell = max(exponents)
    # Orthogonal sum of cyclic pairings or a non-diagonal two-coordinate block.
    def dual(x):
        y = list(x)
        if kind == "swap":
            y[0], y[1] = x[1], x[0]
        if kind == "even":
            y[0], y[1] = 2*x[0] + x[1], x[0] + 2*x[1]
        if kind == "sign":
            y[0] = -x[0]
        return tuple((a * (denominator // m)) % denominator for a, m in zip(y, mods, strict=True))

    values = {x: dual(x) for x in labels}
    assert len(set(values.values())) == len(labels)

    def pairs(x, y):
        return sum(a*b for a,b in zip(values[x], y, strict=True)) % denominator

    zero = {labels[0]}
    k = heights(labels, zero, mods, p, ell)
    assert k == [sum(b >= e for b in exponents) for e in range(1, ell+1)]
    patterns = defaultdict(list)
    cases = Counter()
    for y in labels:
        line = span([y], mods)
        h = heights(labels, line, mods, p, ell)
        drop = tuple(i-j for i, j in zip(k, h, strict=True))
        assert set(drop) <= {0,1}
        patterns[drop].append(y)
        for i in range(1, ell):
            if k[i-1] == k[i]:
                assert drop[i-1] <= drop[i]
        if pairs(y, y):
            continue
        perp = [x for x in labels if pairs(x, y) == 0]
        assert line.issubset(perp) and len(line)*len(perp) == len(labels)
        k2 = heights(perp, line, mods, p, ell)
        twice = [i-j for i,j in zip(h, k2, strict=True)]
        assert set(twice) <= {0,1}
        assert sum(twice) == sum(drop)
        cases["isotropic"] += 1
        if list(drop) != twice:
            cases["different"] += 1
        for t in range(ell + 1):
            assert sum(twice[:t]) >= sum(drop[:t])
        q = sum(a*b for a,b in zip(k,drop,strict=True))
        price = sum(comb(v,2)-comb(w,2) for v,w in zip(k,k2,strict=True))
        assert price >= 2*q - 3*sum(drop)
        assert price <= sum(max(x-j,0) for x in k for j in (1,2))
    for drop, members in patterns.items():
        # Test the order of the entire generated subgroup, not just the elements.
        budget = sum(a*b for a,b in zip(k,drop,strict=True))
        assert len(span(members, mods)) <= p**budget
    for retained in product((0,1), repeat=ell):
        sup = [
            x for pat,words in patterns.items()
            if not any(a*b for a,b in zip(pat, retained, strict=True))
            for x in words
        ]
        assert len(span(sup, mods)) * p**sum(a*b for a,b in zip(k,retained,strict=True)) <= prod(mods)
    cases.update(groups=1, elements=len(labels), masks=len(patterns))
    return cases


def list_cost():
    count = 0
    for k, d in product(range(46), range(19)):
        # A layer can lose zero, one or two cells on each step.
        bottom = max(0, k-2*d)
        delta = comb(k,2) - comb(bottom,2)
        assert delta == sum(max(k-j,0) for j in range(1,2*d+1))
        assert delta <= k + sum(max(k-j,0) for j in range(2,2*d+2))
        count += 1
    return count


def seven_triangles():
    """Recover both tables in §8.4 directly from the binary arrays."""
    vertices = range(21)
    pivot = [[int(i != j and i//3 == j//3) for j in vertices] for i in vertices]
    extras = [[int(i in support) for i in vertices]
              for support in ({0,1,2,3}, {6,7,8,9})]
    # The proposed corner is the identity. Check it by rank alone.
    full = [row + [x[i] for x in extras] for i, row in enumerate(pivot)]
    full += [x + [int(j == k) for k in range(2)] for j, x in enumerate(extras)]
    assert rank(pivot, 0) == rank(full, 0) == 21
    changed = [row[:] for row in full]
    changed[-1][-1] = 0
    assert rank(changed, 0) == 22

    # Read the finite layers from successive rectangular and square matrices.
    # In every case the torsion is killed by two. For each leading square
    # the completed contacts give extra free coordinates in its cokernel.
    heights = []
    for m, n in [(21,21), (21,22), (22,22), (22,23), (23,23)]:
        block = [row[:n] for row in full[:m]]
        heights.append(rank(block,0) - rank(block,2))
    assert heights == [7,6,5,4,3]
    assert [comb(k,2) for k in heights[::2]] == [21,10,3]
    assert 2*sum(heights[:-1:2]) == 24

    small = [row[:-1] for row in pivot[:-1]]
    assert rank(small, 0) == 20
    k = 20 - rank(small, 2)
    assert k == 20 - rank(pivot[:-1], 2) == 6
    old = sum(max(k-j,0) for j in range(3,7))
    new = sum(max(heights[0]-j,0) for j in range(2,6))
    assert (old, new) == (6,14) and new-old == 2*min(4,k)
    return heights, (old, new)


def main():
    print("Seven triangles", seven_triangles())
    total = Counter()
    for p in (2,3,5,7):
        for n in range(1,6):
            for b in combinations_with_replacement(range(1,7), n):
                if p**sum(b) > 260:
                    continue
                total.update(example(p,b,"diagonal"))
                total.update(example(p,b,"sign"))
                if n > 1 and b[0] == b[1]:
                    total.update(example(p,b,"swap"))
                    if p == 2:
                        total.update(example(p,b,"even"))
    assert total["different"] > 0
    print(dict(total), "list-cost checks",list_cost())


if __name__ == "__main__":
    main()
