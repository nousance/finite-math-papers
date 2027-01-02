"""Check the basis and auxiliary mark divisors in the rank-precision paper.

Use the full signed permutation orbit of a two-plane chain (ranks 3 and 4).
The labels on the lower plane may merge even when distinct on the upper one.
"""
from collections import Counter
from fractions import Fraction
from itertools import permutations, product
from math import comb, factorial, perm

if not __debug__:
    raise RuntimeError("Enable assertions.")


def normalize(form):
    sign = next(a for a in form if a)
    return tuple(sign * a for a in form)


def flags():
    """A signed four-term relation, one free label and one attachment."""
    for free in range(5):
        circuit = tuple(i for i in range(5) if i != free)
        for letters in product((-1, 1), repeat=3):
            relation = dict(zip(circuit, (1, *letters), strict=True))
            for attach, s in product(circuit, (-1, 1)):
                yield free, relation, attach, s


def descriptions(free, rel, attach, s, omitted):
    # Coordinates other than the omitted member of the circuit form a basis.
    axes = tuple(i for i in range(5) if i != omitted)
    extra = {i: -rel[omitted] * rel.get(i, 0) for i in axes}
    lower = {
        i: (i == free) - s * (extra[i] if attach == omitted else (i == attach))
        for i in axes
    }
    for k in range(5):
        for marked in permutations(axes, k):
            outside = tuple(i for i in axes if i not in marked)
            if sum(extra[i] != 0 for i in outside) > 1:
                continue
            if any(lower[i] for i in outside):
                continue
            assert len(outside) <= 1
            order = marked + outside
            yield (
                k,
                normalize(tuple(extra[i] for i in order)),
                normalize(tuple(lower[i] for i in order)),
            )


def circuit_orbit():
    grouped = Counter()
    weights = {}
    labelled = 0
    for free, rel, attach, s in flags():
        labelled += 1
        for omitted in rel:
            records = list(descriptions(free, rel, attach, s, omitted))
            assert len(records) == (24 if omitted == attach else 36)
            for key in records:
                grouped[key] += 1
                # q = 5, t = 4. Each outside group has multiplicity one.
                value = Fraction(factorial(5) * 2, 4 * len(records))
                assert weights.setdefault(key, value) == value
    assert len(grouped) == 176
    assert set(grouped.values()) == {240}
    assert sum(weights.values()) == labelled == 320
    print(f"circuit orbit  {sum(grouped.values())} marked chains, "
          f"{len(grouped)} descriptions, {labelled} labelled chains")


def capped_marks():
    # Extend the four-plane example by two unused axes. Test the
    # normalization with a deliberately small cutoff, then with all marks.
    def counts(omitted):
        axes = tuple(i for i in range(7) if i != omitted)
        active = {0, 1, 2, 3} - {omitted}
        needed = {4} | (active if omitted == 0 else {0})
        return Counter(
            k for k in range(7) for mark in permutations(axes, k)
            if needed.issubset(mark) and len(active.difference(mark)) <= 1
        )

    per_basis = [counts(i) for i in range(4)]
    assert per_basis[0] == {4: 24, 5: 240, 6: 720}
    assert all(c == {3: 12, 4: 120, 5: 480, 6: 720} for c in per_basis[1:])
    for cutoff in range(4, 7):
        kept = [sum(v for k, v in c.items() if k <= cutoff) for c in per_basis]
        local = [24 * sum(comb(2, k) * perm(4 + k, k) for k in range(cutoff - 3))]
        local += [sum(
            (comb(4, k-2) - comb(2, k-2)) * factorial(k) for k in range(3, cutoff+1)
        )] * 3
        assert kept == local
        assert sum(Fraction(k, 4 * d) for k, d in zip(kept, local, strict=True)) == 1
        wrong = sum(
            Fraction(k, 4 * sum(c.values())) for k, c in zip(kept, per_basis, strict=True)
        )
        assert (wrong == 1) == (cutoff == 6)
    print("capped marks  4 bases, 3 cutoffs, both mismatched denominators detected")



def copy_planes():
    # Top dimension four, x = six labels. A mark of length k
    # leaves one repeated group type with multiplicity 4 - k.
    marks = sum(perm(4, k) for k in range(5))
    weight = sum(Fraction(factorial(4), marks * factorial(4-k)) for k in range(5))
    assert weight == 1
    # Enumerate the distinct labelled signed partitions by canonicalizing
    # all surjections and all signs relative to the first member of a class.
    planes = set()
    for assignments in product(range(4), repeat=6):
        if len(set(assignments)) != 4:
            continue
        first = tuple(assignments.index(i) for i in assignments)
        for signs in product((-1, 1), repeat=6):
            planes.add(tuple((j, signs[j] * v) for j, v in zip(first, signs, strict=True)))
    assert len(planes) == 65 * 2**(6-4) * weight == 260
    print(f"copy planes  {marks} marks, {len(planes)} signed lifts")


if __name__ == "__main__":
    circuit_orbit()
    capped_marks()
    copy_planes()
