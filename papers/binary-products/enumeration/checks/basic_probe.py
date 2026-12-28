"""Independent verifier of the signed equivalences and all rectangle certificates."""

from collections import Counter
from itertools import product
from math import gcd, lcm
from pathlib import Path
import sys


def indices(word):
    while word:
        low = word & -word
        yield low.bit_length()-1
        word -= low


def eliminate(v, u, j):
    if not v[j]:
        return v
    w = tuple(u[j]*x-v[j]*y for x, y in zip(v, u, strict=True))
    divisor = gcd(*w)
    return tuple(x//divisor for x in w) if divisor else w


def check_span(rows, width):
    """Check real rank and enumerate every projective sign type in the span."""
    pivots = {}
    full = (1 << width)-1
    assert len({min(v, full ^ v) for v in rows}) == len(rows)
    for word in rows:
        assert 0 <= word <= full
        v = tuple(1-2*((word >> j) & 1) for j in range(width))
        for j, u in pivots.items():
            v = eliminate(v, u, j)
        if any(v):
            k = next(i for i, x in enumerate(v) if x)
            for j, u in pivots.items():
                pivots[j] = eliminate(u, v, k)
            pivots[k] = v
    assert len(pivots) == 7
    den = lcm(*(v[i] for i, v in pivots.items()))
    lifted = [tuple(x*(den//v[i]) for x in v) for i, v in pivots.items()]
    columns = tuple(zip(*lifted, strict=True))
    count = 0
    for signs in product((-1, 1), repeat=6):
        if all(abs(col[0]+sum(x*y for x, y in zip(col[1:], signs, strict=True))) == den
               for col in columns):
            count += 1
    assert count == len(rows)


def representatives(stream):
    records = []
    for line in stream:
        index, a, b, *rows = map(int, line.split())
        assert index == len(records) and len(rows) == a and a >= b >= 14
        columns = [sum(((w >> j) & 1) << i for i, w in enumerate(rows)) for j in range(b)]
        check_span(rows, b)
        check_span(columns, a)
        records.append((a, b, rows))
    assert len(records) == 174
    return records


def verify_groups(inputs, transforms, records):
    assert inputs.readline().strip() == "rank 7 spanning forms 841899 shapes 90"
    counts = Counter()
    used, supports = set(), set()
    for line in inputs:
        if line.startswith("total "):
            assert line.strip() == "total 164781 support orbits, 52777 large orbits"
            assert not inputs.read()
            break
        tag, *fields = line.split()
        a, b, area, support, *cols = map(int, fields)
        assert tag == "candidate" and a*b == area and len(cols) == b
        assert 0 < support < 1 << 64 and support.bit_count() == a
        assert support not in supports
        supports.add(support)
        assert all(0 <= x and not x & ~support for x in cols)
        target, i, j, *order = map(int, transforms.readline().split())
        assert 0 <= target < len(records) and 0 <= i < a and 0 <= j < a
        assert sorted(order) == list(range(b))
        used.add(target)
        h, w, rep = records[target]
        assert (a, b) == (h, w)
        # Apply the column permutation and signs encoded by the two anchors.
        # Comparing projective row sets permits independent row signs and permutations.
        pos = list(indices(support))
        transformed = [0]*64
        for k, source in enumerate(order):
            col = cols[source]
            if (col >> pos[j] ^ rep[i] >> k) & 1:
                col ^= support
            for z in indices(col):
                transformed[z] |= 1 << k
        full = (1 << b)-1
        assert {min(transformed[z], full ^ transformed[z]) for z in pos} == {
            min(v, full ^ v) for v in rep
        }
        counts[b] += 1
    else:
        raise ValueError("Incomplete support census")
    assert used == set(range(len(records))) and not transforms.read()
    expected = {14: 52777, 15: 20049, 16: 2112, 17: 136, 18: 27, 19: 0}
    assert {q: sum(n for b, n in counts.items() if b >= q) for q in expected} == expected
    return len(supports)


def verify_rectangles(stream, records):
    histogram = Counter()
    for target, (a, b, rows) in enumerate(records):
        for i, j in product(range(a), range(b)):
            rep, u, v, size, *rect = map(int, stream.readline().split())
            assert (rep, u, v) == (target, i, j)
            assert 1 <= size <= 12 and len(rect) == 2*size
            # Independently evaluate each entry of the pivot-normalized bit board.
            remaining = [sum((((word >> k) ^ (word >> j) ^ (rows[i] >> k)
                               ^ (rows[i] >> j)) & 1) << k for k in range(b))
                         for word in rows]
            for x, y in zip(rect[::2], rect[1::2], strict=True):
                assert 0 < x < 1 << a and 0 < y < 1 << b
                for t in indices(x):
                    assert remaining[t] & y == y
                    remaining[t] ^= y
            assert not any(remaining)
            histogram[size] += 1
    assert not stream.read() and histogram.total() == 41701
    return histogram


def main():
    if not __debug__:
        raise RuntimeError("The finite check requires assertions")
    source, maps, classes, rectangles = map(Path, sys.argv[1:])
    with classes.open() as stream:
        records = representatives(stream)
    with source.open() as stream, maps.open() as transform:
        count = verify_groups(stream, transform, records)
    with rectangles.open() as stream:
        sizes = verify_rectangles(stream, records)
    print(f"Verified {count} signed equivalences, {len(records)} maximal representatives, "
          f"{sizes.total()} pivot partitions, maximum cost {max(sizes)}.")


if __name__ == "__main__":
    main()
