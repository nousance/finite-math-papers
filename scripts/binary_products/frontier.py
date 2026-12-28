"""Inverse questions for Theorem D of the binary products paper.

Use a lower bound on one count. Maximise the other count first, then the
constrained one. The multiplicity is for the resulting maximal pair only.
For example:
    python3 frontier.py --dimension 26 --vertices 36896
    python3 frontier.py --graph-order 25 --balanced
    python3 frontier.py --dimension 4097 --estimate
"""

from __future__ import annotations

import argparse
from dataclasses import dataclass
from itertools import islice
import json


@dataclass(frozen=True)
class Optimum:
    a: int
    b: int
    classes: int
    word: str

    def dual(self):
        return Optimum(self.b, self.a, self.classes, self.word.translate(str.maketrans("IU", "UI")))


def _check(value, minimum):
    if type(value) is not int or value < minimum:
        raise ValueError(f"expected an integer at least {minimum}")


def _targets(m, goal, j):
    """All nontrivial thresholds this layer could need, possibly with repeats."""
    for halves in range(m - j + 1):
        top = ((goal - 1) >> halves) + 1
        if top <= j + 1:
            break
        first = max(j + 2, top - (m - j - halves))
        yield from range(first, min(top, 1 << j) + 1)


def optimum(m, minimum):
    """Maximise stable sets, then cliques, among graphs with >= minimum cliques.

    Return None if impossible. Word omits the first vertex. Internally store
    a U as a 1, preserving leading zeroes by keeping the length separately.
    """
    _check(m, 0)
    _check(minimum, 0)
    if minimum > 1 << m:
        return None
    if minimum <= m + 1:
        return Optimum(m + 1, 1 << m, 1, "I" * max(m - 1, 0))

    layer = {}
    for j in range(2, m + 1):
        prior, layer = layer, {}
        first = (j, 1 << (j - 1), 1, 0)
        for x in _targets(m, minimum, j):
            if x in layer:
                continue
            # U doubles the first count. Its predecessor is always feasible.
            half = (x + 1) // 2
            a, b, count, code = first if half <= j else prior[half]
            best = (2 * a, b + 1, count, 2 * code + 1)
            # I increments the first count. In a nontrivial state x-1 > j.
            if x - 1 <= 1 << (j - 1):
                c, d, other, symbol = prior[x - 1]
                rank = (2 * d, c + 1)
                if rank > (best[1], best[0]):
                    best = (c + 1, 2 * d, other, 2 * symbol)
                elif rank == (best[1], best[0]):
                    best = (best[0], best[1], count + other, best[3])
            layer[x] = best
    a, b, count, code = layer[minimum]
    word = format(code, f"0{m - 1}b").translate(str.maketrans("01", "IU"))
    return Optimum(a, b, count, word)


def balanced(m):
    """Return one maximal pair maximising the smaller count. Its dual also works."""
    _check(m, 0)
    lo, hi = m + 1, (1 << m) + 1
    while hi > lo + 1:
        mid = (lo + hi) // 2
        candidate = optimum(m, mid)
        if candidate.b >= mid:
            lo = mid
        else:
            hi = mid
    return optimum(m, lo)


def polytope(d, *, vertices=None, facets=None):
    """Maximal (vertices, facets), a construction word and affine multiplicity."""
    _check(d, 1)
    if (vertices is None) == (facets is None):
        raise ValueError("give exactly one lower bound")
    minimum = vertices if vertices is not None else facets
    _check(minimum, 0)
    result = optimum(d - 1, (minimum + 1) // 2)
    if result is None:
        return None
    if facets is not None:
        result = result.dual()
    return Optimum(2 * result.a, 2 * result.b, result.classes, result.word)


def _family(m, word, letter):
    """Singletons first. Each larger set has a unique earliest vertex."""
    yield from (1 << i for i in range(m))
    later = 0
    for i in range(m - 1, -1, -1):
        subset = later
        while subset:
            yield (1 << i) | subset
            subset = (subset - 1) & later
        if i and word[i - 1] == letter:
            later |= 1 << i


def basic_rows(m, rows, columns):
    """Yield a basic zero-one matrix with the given rank and dimensions."""
    _check(m, 1)
    _check(rows, m)
    _check(columns, m)
    solution = optimum(m, rows + 1)
    if solution is None or solution.b <= columns:
        raise ValueError("dimensions impossible for this rank")
    stable = list(islice(_family(m, solution.word, "I"), columns))
    for mask in islice(_family(m, solution.word, "U"), rows):
        yield [(mask & other).bit_count() for other in stable]


def coordinates(d, word, index, *, facet=False):
    """One vertex, or one outward facet normal with right-hand side 1.

    Coordinates start at a segment in dimension 1 and a square in dimension 2.
    A prism duplicates each vertex with new last coordinate -1, +1. A
    bipyramid appends its two apices after the embedded old vertices. For
    normals these instructions exchange roles.
    """
    _check(d, 1)
    _check(index, 0)
    if len(word) != max(0, d - 2) or set(word) - set("IU"):
        raise ValueError("wrong construction word")
    size = 2
    rules = []
    for letter in ("U" if d >= 2 else "") + word:
        duplicate = (letter == "U") != facet
        rules.append((duplicate, size))
        size = 2 * size if duplicate else size + 2
    if index >= size:
        raise ValueError("index out of range")
    point = [0] * d
    for k in range(d - 1, 0, -1):
        duplicate, old = rules[k - 1]
        if duplicate:
            point[k] = 2 * (index & 1) - 1
            index >>= 1
        elif index >= old:
            point[k] = 2 * (index - old) - 1
            return point
    point[0] = 2 * index - 1
    return point


def estimate(m):
    """Return runs of a threshold word, its two counts and a rigorous upper bound.

    Runs include the initial dummy step, always I. The estimate bounds the
    maximum of the smaller count on graphs of order m, from both sides.
    """
    _check(m, 4096)
    center = (m - 1 + m.bit_length() - 1) // 2
    best = None
    for s in range(center - 1, center + 2):
        r = m - s

        def score(t):
            return (s + t + 2) << (r - 1), (1 << s) + (1 << (s - t)) + r - 1

        # The first count increases with t, the second decreases.
        lo, hi = 0, s + 1
        while hi > lo + 1:
            mid = (lo + hi) // 2
            a, b = score(mid)
            if a <= b:
                lo = mid
            else:
                hi = mid
        choices = [
            (((s + 1) << r, (1 << s) + r), (s, r)),
            (((s + 7) << (r - 2), (1 << (s + 1)) + r - 2), (1, 2, s - 1, r - 2)),
        ]
        choices.extend((score(t), (t, 1, s - t, r - 1)) for t in (lo, hi) if 1 <= t < s)
        for (a, b), runs in choices:
            candidate = (min(a, b), a, b, runs)
            if best is None or candidate > best:
                best = candidate
    value, a, b, runs = best
    return runs, a, b, value + ((value * m) >> (m // 100))


def _safe(value):
    # Avoid the interpreter's decimal digit limit for very large answers.
    return hex(value) if type(value) is int and value.bit_length() > 2000 else value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    kind = parser.add_mutually_exclusive_group(required=True)
    kind.add_argument("--graph-order", type=int)
    kind.add_argument("--dimension", type=int)
    kind.add_argument("--basic-rank", type=int)
    request = parser.add_mutually_exclusive_group(required=True)
    for option in ("vertices", "facets", "cliques", "stable-sets"):
        request.add_argument("--" + option, type=int)
    request.add_argument("--balanced", action="store_true")
    request.add_argument("--square", action="store_true", help="largest basic square order")
    request.add_argument("--shape", type=int, nargs=2, metavar=("ROWS", "COLS"),
                         help="write a basic matrix to standard output")
    request.add_argument("--estimate", action="store_true")
    parser.add_argument("--vertex", type=int, help="return this vertex (zero based)")
    parser.add_argument("--facet", type=int, help="return this facet normal (zero based)")
    args = parser.parse_args()

    if args.basic_rank is not None:
        if args.vertex is not None or args.facet is not None:
            parser.error("coordinate queries need a polytope")
        try:
            _check(args.basic_rank, 1)
            if args.square:
                best = balanced(args.basic_rank)
                print(json.dumps({"real_rank": args.basic_rank, "order": min(best.a, best.b) - 1,
                                  "word": best.word}))
            elif args.shape:
                for row in basic_rows(args.basic_rank, *args.shape):
                    print(*row)
            else:
                parser.error("use --square or --shape with --basic-rank")
        except ValueError as exc:
            parser.error(str(exc))
        return
    is_poly = args.dimension is not None
    m = args.dimension - 1 if is_poly else args.graph_order
    factor = 2 if is_poly else 1
    first, second = ("vertices", "facets") if is_poly else ("cliques", "stable_sets")
    extra = args.vertex is not None or args.facet is not None
    if extra and (not is_poly or args.estimate):
        parser.error("coordinate queries need an exact polytope request")
    output = {"dimension": m + 1} if is_poly else {"graph_order": m}
    try:
        if args.estimate:
            runs, a, b, high = estimate(m)
            output.update({
                first: factor * a, second: factor * b,
                "lower": factor * min(a, b), "upper": factor * high, "runs_from_I": runs,
            })
        else:
            x, y = getattr(args, first), getattr(args, second)
            if args.balanced:
                result = balanced(m)
            elif x is not None or y is not None:
                lower = x if x is not None else y
                _check(lower, 0)
                result = optimum(m, (lower + factor - 1) // factor)
                if result and y is not None:
                    result = result.dual()
            else:
                parser.error("use a quota appropriate to the selected object")
            if result is None:
                parser.error("the lower bound is impossible")
            output.update({
                first: factor * result.a, second: factor * result.b,
                "classes_at_this_pair": result.classes, "word": result.word,
            })
            if args.vertex is not None:
                output["vertex"] = coordinates(m + 1, result.word, args.vertex)
            if args.facet is not None:
                output["normal"] = coordinates(m + 1, result.word, args.facet, facet=True)
    except ValueError as exc:
        parser.error(str(exc))
    print(json.dumps({key: _safe(v) for key, v in output.items()}))


if __name__ == "__main__":
    main()
