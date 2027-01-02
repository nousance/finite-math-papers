"""Check the dense formulas via observed pivot orders, through density 7/16.

The orbit generator (large_verify.py) never consults the formulas under
test. This file first reconstructs the polynomials from its catalogue,
then compares them with the predictions and independent small-rank data.
"""
from argparse import ArgumentParser
from collections import Counter, defaultdict
from fractions import Fraction as Q
from itertools import combinations, permutations, product
from math import comb, factorial
from pathlib import Path
from runpy import run_path


HERE = Path(__file__).resolve().parent
gen = run_path(str(HERE / "large_verify.py"))
HALF = Q(1, 2)
OLD = Q(15, 32)
CUT = Q(7, 16)


def clean(data):
    return {key: value for key, value in data.items() if value}


def term(rho, k, extra, labelled, h):
    """One orbit on a fixed k-subset of the axes."""
    result = Counter()
    m = len(extra)
    for t in range(m + 1):
        for chosen in combinations(extra, t):
            for u, count in enumerate(gen["pivot_lists"](k, chosen)):
                c = (-1)**(m - t) * labelled * Q(count, factorial(k + u))
                result[rho, t, u] += c
                if h:
                    result[HALF, t, u] -= h * c
    return clean(result)


def star(m):
    """For one (m+2)-set. There are two choices of relative core sign."""
    k = m + 2
    rho = HALF + Q(1, 2**(m + 1))
    labelled = 2**(m + 1) * comb(k, 2)
    result = Counter()
    for t in range(m + 1):
        for u in range(t + 1):
            c = Q((-1)**(m-t) * labelled * comb(m, t) * comb(t, u), (u+1)*2**u)
            result[rho, t, u] += c
            result[HALF, t, u] -= c
    return clean(result)


def orbit_size(forms):
    """Orbit-stabilizer check, independent of the insertion counts.

    Enumerate all row permutations and row signs. Column matches within
    each antipodal class are arbitrary permutations. Only zero columns
    admit two orientations once a match is made.
    """
    def point(column):
        for v in column:
            if v:
                return column if v > 0 else tuple(-x for x in column)
        return column

    m = len(forms)
    if not m:
        return 1
    r = len(forms[0].row)
    columns = Counter(point(c) for c in zip(*(f.row for f in forms)))
    zero = columns[(0,)*m]
    stabilizer = 0
    # Most candidates fail on the first column class.
    for order in permutations(range(m)):
        if any(forms[i].denominator != forms[j].denominator for i, j in enumerate(order)):
            continue
        for signs in product((1, -1), repeat=m-1):
            action = tuple(zip(order, (1, *signs)))
            for col, n in columns.items():
                image = point(tuple(s*col[j] for j, s in action))
                if columns.get(image) != n:
                    break
            else:
                stabilizer += 2  # simultaneous sign reversal
    stabilizer *= 2**zero
    for n in columns.values():
        stabilizer *= factorial(n)
    size, rem = divmod(2**r * factorial(r), stabilizer)
    assert not rem
    return size


def catalogue(path):
    # Input rows are k, m, domain size, star flag, multiplicity, d/coefficients.
    # The d is a denominator, not a coefficient on the left of a division.
    weights = defaultdict(Counter)
    weights[0][Q(1), 0, 0] = Q(1)
    weights[2][HALF, 0, 0] = Q(-2)
    zero = tuple(gen["zero_sets"](9, 128))
    assert len(zero) == 72
    maxima = Counter()
    counts = Counter()
    seen = set()
    stars = set()
    for line in path.read_text().splitlines():
        fields = line.split()
        k, m, size, is_star, mult = map(int, fields[:5])
        forms = []
        region = (1 << 256) - 1
        for text in fields[5:]:
            d, numerators = text.split("/")
            row = tuple(map(int, numerators.split(",")))
            assert len(row) == 9
            test = gen["Test"](int(d), row, gen["mask"](row, int(d)))
            region &= test.mask
            forms.append(test)
        assert region.bit_count() == size and size >= 112
        assert m == len(forms) and is_star == gen["star"](forms)
        assert mult == orbit_size(forms)
        key = gen["key"](forms)
        assert key not in seen
        seen.add(key)
        counts[size] += 1
        maxima[k] = max(maxima[k], size)
        if k == 0:
            assert (m, mult) == (0, 1)
            continue
        if k == 9:
            assert is_star or (m == 1 and all(abs(v) == 1 for v in forms[0].row))
        support = [i for i in range(9) if any(f.row[i] for f in forms)]
        assert len(support) == k
        compact = [f._replace(row=tuple(f.row[i] for i in support)) for f in forms]
        labelled, rem = divmod(mult, comb(9, k))
        assert labelled > 0 and rem == 0
        h = sum(not z & ~region for z in zero)
        item = term(Q(size, 256), k, compact, labelled, h)
        weights[k].update(item)
        if is_star:
            assert item == star(m) and k == m + 2 and m not in stars
            stars.add(m)
    assert maxima == {0: 256, 3: 192, 4: 160, 5: 160, 6: 144, 7: 140, 8: 130, 9: 129}
    assert stars == set(range(2, 8))
    assert len(seen) == 105 and sum(n for x, n in counts.items() if x >= 120) == 44
    print("Rank-nine shapes by projective size", sorted(counts.items(), reverse=True))
    print("Maximum size at each support", sorted(maxima.items()))
    # The only further isolated form is the eleven-term sum.
    extra = [gen["Test"](1, (1,) * 11, 0)]
    weights[11].update(term(Q(231, 512), 11, extra, 2**10, 0))
    return {k: clean(block) for k, block in weights.items()}


def weights(r, blocks):
    out = Counter()
    for k, block in blocks.items():
        if k > r:
            continue
        for key, value in block.items():
            out[key] += comb(r, k) * value
    for m in range(8, r - 1):
        for key, value in star(m).items():
            out[key] += comb(r, m + 2) * value
    return clean(out)


def marginal(poly):
    out = Counter()
    for (rho, t, u), c in poly.items():
        out[rho, u] += c
    return clean(out)


def census(r, poly):
    n = 2**(r-1)
    least = (7*n+15)//16
    answers = Counter()
    for (rho, t, u), c in poly.items():
        x = rho*n
        assert x.denominator == 1
        coeff = c * Q(factorial(r+u), n*factorial(r))
        for a in range(least, int(x)+1):
            answers[a, r+u, r+t] += coeff*comb(int(x), a)*factorial(a)
    assert all(v >= 0 and v.denominator == 1 for v in answers.values())
    return clean(answers)


def ordered(joint):
    ordinary = Counter()
    for (a, b, q), value in joint.items():
        ordinary[a-1, b-1] += int(value)
    for (i, j), value in list(ordinary.items()):
        assert ordinary.get((j, i), value) == value
        ordinary[j, i] = value
    return ordinary


def show_new(blocks):
    for k, terms in sorted(blocks.items()):
        for (rho, u), value in sorted(marginal(terms).items()):
            if rho < OLD:
                print("density", rho, "support", k, "observed", u, "weight", value)


def check_new_coefficients(blocks):
    # Independent transcription of the formula in Independent.md.
    expected = {
        5: [40, 160, 240, Q(560, 3), 20], 6: [0, 240, 480, 360],
        7: [0, Q(2240, 9), 280], 8: [128],
    }
    wanted = {(CUT, k, u): c for k, row in expected.items()
              for u, c in enumerate(row, 1) if c}
    wanted[Q(231, 512), 11, 1] = Q(256, 3)
    obtained = {(rho, k, u): c for k, block in blocks.items()
                for (rho, u), c in marginal(block).items() if rho < OLD}
    assert obtained == wanted

    def signs(r):
        a = sum((-1)**u * c * comb(r, k) for (rho, k, u), c in obtained.items() if rho == CUT)
        b = sum((-1)**u * (r+u) * c * comb(r, k)
                for (rho, k, u), c in obtained.items() if rho == CUT)
        return a / comb(r, 5), b / comb(r, 5)

    assert all(min(signs(r)) > 0 for r in range(5, 14))
    for i, degree in enumerate((3, 4)):
        values = [signs(r)[i] for r in range(14, 14+degree+1)]
        initial = []
        while values:
            initial.append(values[0])
            values = [b-a for a, b in zip(values, values[1:])]
        assert all(a < 0 for a in initial)
        print(("Threshold", "Resonance")[i], "differences at 14", *initial)


def main():
    ap = ArgumentParser(description=__doc__)
    ap.add_argument("direct", type=Path, help="new results of large_verify.py")
    ap.add_argument("--growth", type=Path, help="rank 2 to 7 census from next.sh")
    ap.add_argument("--parallel", type=Path, help="optional second implementation, not in this folder")
    args = ap.parse_args()
    assert (args.direct/"orbits9.txt").read_bytes() == (HERE/"large_orbits9.txt").read_bytes()
    blocks = catalogue(args.direct/"orbits9.txt")
    show_new(blocks)
    check_new_coefficients(blocks)
    cap = run_path(str(HERE/"capacity.py"))
    if args.growth:
        seed = cap["residuals"](args.growth)
    if args.parallel:
        parallel = run_path(str(args.parallel))
    for r in range(2, 10):
        poly = weights(r, blocks)
        joint = census(r, poly)
        direct = {}
        for line in (args.direct/f"direct{r}.txt").read_text().splitlines():
            a, b, q, count = map(int, line.split())
            assert r <= b <= q and a >= r and (a, b, q) not in direct and count > 0
            direct[a, b, q] = count
        assert direct == joint
        subset = {key: v for key, v in joint.items() if key[0]*32 >= 15*2**(r-1)}
        if args.growth:
            if r <= 7:
                full = cap["read"](args.growth, r)
                assert joint == {key: v for key, v in full.items() if key[0]*16 >= 7*2**(r-1)}
            assert cap["invert"](direct, r) == cap["weights"](r, seed)
        if args.parallel:
            assert ordered(subset) == parallel["dense_table"](r)
        print("Rank", r, "7/16 joint and ordered", len(joint), len(ordered(joint)),
              "15/32 joint and ordered", len(subset), len(ordered(subset)))
    if args.growth:
        for r in range(2, 25):
            old = {key: v for key, v in weights(r, blocks).items() if key[0] >= OLD}
            assert old == cap["weights"](r, seed)
        print("Capacity identity matches through rank 24, including the 15/32 boundary.")
    if args.parallel:
        for r in range(2, 25):
            old = {(int(x*2**(r-1)), u): c
                   for (x, u), c in marginal(weights(r, blocks)).items() if x >= OLD}
            assert old == parallel["weights"](r)
        print("One-variable identity matches the parallel formula through rank 24.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Assertions are required.")
    main()
