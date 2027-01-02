"""Maximise the two polar lattice counts by closing sets above a spanning basis."""

from itertools import combinations, permutations, product

from .polar import determinant, dot, mod_rank, product_bound, signed_vectors, solve

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def transformations(d, vectors):
    index = {a: i for i, a in enumerate(vectors)}
    for p in permutations(range(d)):
        for signs in product([-1, 1], repeat=d-1):
            t = []
            for x in vectors:
                y = tuple(x[i] * a for i, a in zip(p, (1,) + signs))
                t.append(index[y] if y in index else index[tuple(-i for i in y)])
            yield tuple(t)


def orbit_representatives(d, vectors):
    """Allow coordinate permutations and independent sign changes on the original rows."""
    actions = list(transformations(d, vectors))
    seen = set()
    for choice in combinations(range(len(vectors)), d):
        if choice in seen:
            continue
        orbit = {tuple(sorted(t[i] for i in choice)) for t in actions}
        seen.update(orbit)
        basis = [vectors[i] for i in choice]
        if determinant(basis):
            yield basis, len(orbit)


def all_masks(conditions, full):
    """Intersect all distinct row feasibility masks, recording each result once."""
    seen = {full}
    for condition in sorted(set(conditions)):
        if condition != full:
            seen.update({value & condition for value in seen})
    return seen


def closures(d):
    vectors = signed_vectors(d)
    full = (1 << len(vectors)) - 1
    frames = orbits = checked = 0
    best = 0
    winners = {}
    for columns, size in orbit_representatives(d, vectors):
        frames += size
        orbits += 1
        # Coordinates are answers on the independent columns. A proposed new
        # column either accepts or excludes each possible row.
        candidates = [solve(columns, word) for word in vectors]
        conditions = [
            sum(1 << i for i, x in enumerate(candidates) if dot(x, y) in (-1, 0, 1))
            for y in vectors
        ]
        for mask in all_masks(conditions, full):
            allowed = [j for j, t in enumerate(conditions) if t & mask == mask]
            a, b = mask.bit_count()*2+1, 2*len(allowed)+1
            checked += 1
            assert product_bound(a, b, d, d)
            if a * b < best:
                continue
            if a * b > best:
                best = a * b
                winners = {}
            if (a, b) in winners:
                continue
            x = [row for i, row in enumerate(candidates) if mask >> i & 1]
            y = [vectors[j] for j in allowed]
            table = [[dot(a0, b0) for b0 in y] for a0 in x]
            assert all(t in (-1, 0, 1) for row in table for t in row)
            h = mod_rank(table)
            assert product_bound(a, b, d, h)
            winners[a, b] = y
    print("rank", d, "frames", frames, "orbits", orbits, "closures", checked,
          "maximum", best, "sizes", sorted(winners))
    print("one set of columns up to sign:", winners[max(winners)])
    return best


if __name__ == "__main__":
    for d, target in enumerate([9, 49, 195, 729], 1):
        assert closures(d) == target
