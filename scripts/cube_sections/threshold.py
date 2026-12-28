"""Three-way comparison of the density of affine binary tests. Paper 7, Appendix C."""

from __future__ import annotations

import argparse
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from itertools import islice, product
import json
import sys
from typing import Iterable


@dataclass(frozen=True)
class Test:
    """offset + sum(weight * x[index]) in {0, target}. Indices start at zero."""

    offset: int
    terms: tuple[tuple[int, int], ...]
    target: int = 1

    @classmethod
    def dense(cls, row: list[int]) -> Test:
        if len(row) < 2 or any(type(c) is not int for c in row):
            raise ValueError("each record must be integral with offset and target")
        return cls(
            row[0],
            tuple((i, c) for i, c in enumerate(row[1:-1]) if c),
            row[-1],
        )


def checked_rows(k: int, tests: Iterable[Test]) -> tuple[Test, ...]:
    if type(k) is not int or k < 0:
        raise ValueError("expected a nonnegative number of variables")
    rows = tuple(tests)
    for row in rows:
        if type(row.offset) is not int or type(row.target) is not int or not row.target:
            raise ValueError("expected an integer offset and a nonzero integer target")
        seen = set()
        for i, c in row.terms:
            if type(i) is not int or not 0 <= i < k or i in seen:
                raise ValueError("out-of-range or repeated index")
            if type(c) is not int or not c:
                raise ValueError("sparse terms require nonzero integer coefficients")
            seen.add(i)
    return rows


@dataclass(frozen=True)
class Comparison:
    sign: str
    subsystem: tuple[int, ...]
    controls: tuple[int, ...]
    retained: Fraction | None
    tail: bool | None
    determining_inputs: tuple[int, ...] | None


def last_position(alpha: Fraction, terms: int) -> int:
    """Position of the (terms + 1)st one, or of the last one if earlier."""
    remainder, denominator = alpha.as_integer_ratio()
    pos = 0
    for _ in range(terms + 1):
        shift = denominator.bit_length() - remainder.bit_length()
        if remainder << shift < denominator:
            shift += 1
        pos += shift
        remainder = (remainder << shift) - denominator
        if not remainder:
            break
    return pos


def branch(rows: tuple[Test, ...], x: dict[int, int]):
    """Return forced bits with one witness each, or a contradiction of size <= 2."""
    forced = {}
    for index, row in enumerate(rows):
        base = row.offset
        free = None
        for i, c in row.terms:
            if i in x:
                base += c * x[i]
            elif free is None:
                free = (i, c)
            else:
                raise ValueError("test has more than one input outside the controls")
        zero = base in (0, row.target)
        if free is None:
            if not zero:
                return None, (index,)
            continue
        i, c = free
        one = base + c in (0, row.target)
        if not zero and not one:
            return None, (index,)
        if zero and one:
            continue
        if i in forced and forced[i][0] != int(one):
            return None, (forced[i][1], index)
        forced[i] = (int(one), index)
    return forced, ()


def compare(
    k: int,
    tests: Iterable[Test],
    alpha: Fraction,
    *,
    max_controls: int | None = None,
) -> Comparison:
    """Compare exactly. A resource limit, if set, raises rather than guessing."""
    if not isinstance(alpha, Fraction) or not 0 < alpha <= 1:
        raise ValueError("alpha must be a Fraction in (0, 1]")
    if max_controls is not None and (type(max_controls) is not int or max_controls < 0):
        raise ValueError("max_controls must be a nonnegative integer")
    rows = checked_rows(k, tests)
    a, b = alpha.as_integer_ratio()
    chosen = []
    exposed = set()
    for index, row in enumerate(rows):
        fresh = [i for i, _ in row.terms if i not in exposed]
        if len(fresh) < 2:
            continue
        chosen.append(index)
        exposed.update(fresh)
        if (4 + len(exposed)) * a**2 > 4 * b**2 or 3**len(chosen) * b < 4**len(chosen) * a:
            return Comparison("<", tuple(chosen), tuple(sorted(exposed)), None, None, None)

    controls = tuple(sorted(exposed))
    h = len(controls)
    if max_controls is not None and h > max_controls:
        raise ValueError(f"comparison would enumerate 2^{h} control assignments")
    # Use the actual number of control assignments, never the worst-case 2^H.
    terms = 1 << h
    cutoff = last_position(alpha, terms) + terms
    kept = Counter()
    tail = False
    subsystem = set()
    relevant = set(controls)
    for bits in product((0, 1), repeat=h):
        forced, conflict = branch(rows, dict(zip(controls, bits)))
        if forced is None:
            subsystem.update(conflict)
            continue
        subsystem.update(row for _, row in islice(forced.values(), cutoff + 1))
        exponent = h + len(forced)
        if exponent > cutoff:
            tail = True
        else:
            kept[exponent] += 1
            relevant.update(forced)
    power = max(kept, default=0)
    numerator = sum(count << (power - e) for e, count in kept.items())
    retained = Fraction(numerator, 1 << power)
    if retained < alpha:
        sign = "<"
    elif retained > alpha or tail:
        sign = ">"
    else:
        sign = "="
    return Comparison(
        sign,
        tuple(sorted(subsystem)),
        controls,
        retained,
        tail,
        tuple(sorted(relevant)) if sign == "=" else None,
    )


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("alpha", type=Fraction, help="a rational threshold in (0, 1]")
    parser.add_argument("--star", type=int, help="use a star with this many leaves")
    parser.add_argument("--max-controls", type=int, help="refuse a larger enumeration")
    args = parser.parse_args()
    try:
        if args.star is None:
            data = json.load(sys.stdin)
            k = data["variables"]
            if any(len(row) != k + 2 for row in data["tests"]):
                raise ValueError("a record must contain variables + 2 integers")
            tests = (Test.dense(row) for row in data["tests"])
        else:
            if args.star < 0:
                raise ValueError("expected a nonnegative number of leaves")
            k = args.star + 1
            tests = (Test(0, ((0, 1), (i, 1))) for i in range(1, k))
        result = compare(k, tests, args.alpha, max_controls=args.max_controls)
    except (KeyError, TypeError, ValueError) as error:
        parser.error(str(error))
    print(json.dumps({
        "sign": result.sign,
        "subsystem": result.subsystem,
        "controls": result.controls,
        "retained": str(result.retained) if result.retained is not None else None,
        "tail": result.tail,
        "determining_inputs": result.determining_inputs,
    }))


if __name__ == "__main__":
    main()
