"""Read completed point profiles, then count ordered tables by greedy column pivots."""
from collections import Counter
from math import comb, factorial
from pathlib import Path
import sys


def column_counter(r):
    # For an axis set K the array entry with index t counts ordered lists
    # of length |K|+t having had exactly K as their greedy pivot axes.
    end = 1 << r
    size = [k.bit_count() for k in range(end)]
    parents = [[k ^ (1 << j) for j in range(r) if k >> j & 1] for k in range(end)]
    supersets = [[k for k in range(end) if k & s == s] for s in range(end)]
    units = [1 << j for j in range(r)]
    initial = [[factorial(d)] for d in size]

    def count(profile):
        extra = [0] * end
        singleton = []
        for s in profile:
            assert 0 < s < end
            if s & (s-1) == 0:
                singleton.append(s)
            else:
                for k in supersets[s]:
                    extra[k] += 1
        assert singleton == units
        rows = initial.copy()
        for k, e in enumerate(extra):
            if e == 0:
                continue
            row = [0] * (e+1)
            for parent in parents[k]:
                for t, n in enumerate(rows[parent]):
                    row[t] += n
            for t in range(1, e+1):
                row[t] += (e+1-t) * row[t-1]
            rows[k] = row
        assert rows[-1][0] == factorial(r) and len(rows[-1]) == len(profile)-r+1
        return rows[-1]

    return count


def joint_counts(source, r):
    """Count binary matrices with a−1 rows and b−1 columns, by sign capacity."""
    count = column_counter(r)
    totals = Counter()
    profiles = 0
    for line in source:
        q, *data = map(int, line.split())
        profile = data[:q]
        start = data[q]
        weights = data[q+1:]
        assert r <= q <= 2**(r-1) and r <= start <= start+len(weights)-1 <= 2**(r-1)
        assert weights and min(weights) >= 0 and weights[0] and weights[-1]
        columns = count(profile)
        for a, weight in enumerate(weights, start):
            if not weight:
                continue
            for b, value in enumerate(columns, r):
                totals[a, b, q] += weight * value
        profiles += 1
    result = {}
    denominator = factorial(r) * 2**(r-1)
    for (a, b, q), weight in totals.items():
        value, rem = divmod(weight * factorial(a), denominator)
        assert rem == 0 and value > 0
        assert value % factorial(a-1) == value % factorial(b-1) == 0
        result[a, b, q] = value
    print(f"Rank {r} signs, {profiles} profiles, {len(result)} capacity cells")
    return result


def coefficients(joint, r):
    c = Counter()
    for (a, b, q), value in joint.items():
        c[r-1, a-1, b-1] += value
    for (d, i, j), n in c.items():
        assert n == c[d, j, i]
    print(f"Rank {r-1} binary, {len(c)} ordered cells")
    return c


def whitney(joint, r):
    # Projective capacity q counts the zero binary vector as well.
    first = Counter()
    second = Counter()
    for (a, b, q), value in joint.items():
        sets = value // factorial(b-1)
        first[a, q] += (-1)**(b-r) * sets
        if b == q:
            second[a, q] += sets
    assert first.keys() == second.keys()
    weights = {}
    for a in range(r, 2**(r-1)+1):
        keys = [key for key in second if key[0] == a]
        for key in keys:
            q = key[1]
            assert 0 < second[key] <= first[key]
            if r > 1:
                assert first[key] <= second[key] * comb(q-2, r-2)
            else:
                assert first[key] == second[key] == 1
            # A saturated space with q-1 nonzero vectors contributes
            # exactly the spanning subsets of these vectors.
            prev, denom = 0, 1
            for b in range(r, q+1):
                ways = joint[a, b, q] // factorial(b-1)
                choices = second[key] * comb(q-1, b-1)
                assert ways <= choices and prev*choices <= ways*denom
                if r > 1 and b > 2**(r-2):
                    assert ways == choices
                prev, denom = ways, choices
            # Coefficients at x=1 of the sum of Tutte polynomials
            # over the saturated spaces. These count basis activities.
            for t in range(q-r+1):
                value = sum(
                    (-1)**(b-r-t) * comb(b-r, t) * (joint[a, b, q] // factorial(b-1))
                    for b in range(t+r, q+1)
                )
                assert value >= 0
                if t == 0:
                    assert value == first[key]
        weights[a] = (sum(first[k] for k in keys), sum(second[k] for k in keys))
    assert weights[r][1] == 1
    return weights


def render(data):
    return "".join(" ".join(map(str, (*key, data[key]))) + "\n" for key in sorted(data))


def main():
    if not __debug__:
        raise RuntimeError("Python assertions required")
    path = Path(sys.argv[1])
    r = int(sys.argv[2])
    assert 1 <= r <= 7
    with (path / f"profiles{r}.txt").open() as source:
        joint = joint_counts(source, r)
    c = coefficients(joint, r)
    weights = whitney(joint, r)
    (path / f"joint{r}.txt").write_text(render(joint))
    (path / f"coefficients{r-1}.txt").write_text(render(c))
    (path / f"whitney{r-1}.txt").write_text(
        "".join(f"{a} {w} {f}\n" for a, (w, f) in weights.items())
    )
    stirling = [1] + [0] * 2**(r-1)
    for n in range(r+4):
        stirling = [0] + [stirling[j-1]+j*stirling[j] for j in range(1, len(stirling))]
        if n >= r-1:
            w = sum(stirling[a]*first for a, (first, second) in weights.items())
            f = sum(stirling[a]*second for a, (first, second) in weights.items())
            print(f"n={n}, unsigned first {w}, second {f}")


if __name__ == "__main__":
    main()
