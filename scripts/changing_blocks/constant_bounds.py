"""Lower bounds for the constant C in Part 1 of Theorem 1.2, in exact arithmetic (Table 2).

constant_examples.json holds pairs of mixtures: for each case m, b, h, n = 2h-1, the types as
fractions and one weight for each type. The positive weights belong to one mixture and the
negative weights to the other, up to a common factor. For h > 1 they were found by a search, so
they give lower bounds for C and no more. For h = 1 the values are exact, as the paper shows. For each case the program checks that there are at most h types
on each side, and prints  TV(all labels kept) / max over B of TV(labels lost in B).
"""
from concurrent.futures import ProcessPoolExecutor
from fractions import Fraction
from itertools import combinations
from math import factorial, floor, prod
from pathlib import Path
import json


def counts(m, n):
    if m == 1:
        yield (n,)
        return
    for a in range(n + 1):
        for rest in counts(m - 1, n - a):
            yield (a,) + rest


def bound(m, b):
    """F(m, b)"""
    return prod(factorial((m + j) // (b - 1)) for j in range(b - 1))


def ratio(case):
    m, b, h, n = (case[k] for k in "mbhn")
    types = [[Fraction(x) for x in p] for p in case["types"]]
    weights = [Fraction(w) for w in case["weights"]]
    assert n == 2 * h - 1 and 2 * h < bound(m, b)
    assert sum(weights) == 0 and all(sum(p) == 1 and min(p) >= 0 for p in types)
    assert sum(w > 0 for w in weights) <= h and sum(w < 0 for w in weights) <= h
    # whole numbers: every type gets the same denominator, which cancels in the ratio
    common = [prod({x.denominator for x in p}) for p in types]
    powers = [[[(x * c).numerator ** e for e in range(n + 1)] for x in p] for p, c in zip(types, common)]
    scaled = [w / c**n for w, c in zip(weights, common)]
    kept = {}
    for a in counts(m, n):
        c = factorial(n) // prod(map(factorial, a))
        kept[a] = c * sum(w * prod(q[i][a[i]] for i in range(m)) for w, q in zip(scaled, powers))
    worst = 0
    for B in combinations(range(m), b):
        lost = {}
        for a, v in kept.items():
            key = tuple(a[i] for i in range(m) if i not in B), tuple(sorted(a[i] for i in B))
            lost[key] = lost.get(key, 0) + v
        worst = max(worst, sum(map(abs, lost.values())))
    return sum(map(abs, kept.values())) / worst


def main():
    cases = json.loads((Path(__file__).parent / "constant_examples.json").read_text())
    with ProcessPoolExecutor(4) as pool:
        for case, r in zip(cases, pool.map(ratio, cases)):
            m, b, h = (case[k] for k in "mbh")
            print(f"m={m} b={b} F/2={bound(m, b) // 2:2d} h={h:2d} n={case['n']:2d}   C >= {floor(r * 1000) / 1000:.3f}")


if __name__ == "__main__":
    main()
