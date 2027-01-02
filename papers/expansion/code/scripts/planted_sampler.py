#!/usr/bin/env python3
"""Exact rational sampling of canonical signed-copy witnesses.

For fixed defect k, sample a witness with probability proportional to its
event probability, then sample the independent-entry sign matrix conditional
on that witness. Inverse-multiplicity rejection gives exactly the original
law conditioned on having at least one level-k copy witness (U). It does not
give exact conditioning on corank >= k (D); the formal theorem bounds that
difference by P(D minus U)/P(D).

All choices use integer draws and Fraction weights, with no floating-point
probability approximation. Randomness is supplied by a random.Random-style
object. The number of block types depends on k, not on the matrix size.
"""
from __future__ import annotations

import argparse
from bisect import bisect_right
from collections import Counter
from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import accumulate
from math import comb, factorial, lcm, prod
import json
import random
from typing import Iterator, Literal, Sequence

Matrix = tuple[tuple[int, ...], ...]


def _matrix(value: Sequence[Sequence[int]]) -> Matrix:
    result = tuple(tuple(row) for row in value)
    if not result or any(len(row) != len(result) for row in result):
        raise ValueError("A nonempty square matrix is required")
    if any(entry not in (-1, 1) for row in result for entry in row):
        raise ValueError("Matrix entries must be -1 or +1")
    return result


@dataclass(frozen=True)
class SignedBlock:
    """Sorted row indices, with signs relative to the least-index root."""

    indices: tuple[int, ...]
    signs: tuple[int, ...]

    def __post_init__(self) -> None:
        if len(self.indices) < 2 or tuple(sorted(set(self.indices))) != self.indices:
            raise ValueError("Block indices must be distinct, sorted, and nontrivial")
        if len(self.signs) != len(self.indices) or self.signs[0] != 1:
            raise ValueError("Block signs must have the root sign +1")
        if any(sign not in (-1, 1) for sign in self.signs):
            raise ValueError("Block signs must be -1 or +1")

    @property
    def negative(self) -> int:
        return self.signs.count(-1)

    def mass(self, p: Fraction) -> Fraction:
        a, b = len(self.indices) - self.negative, self.negative
        q = 1 - p
        return p**a * q**b + p**b * q**a


@dataclass(frozen=True)
class CopyWitness:
    side: Literal["row", "column"]
    blocks: tuple[SignedBlock, ...]

    def validate(self, n: int, k: int) -> None:
        if self.side not in ("row", "column"):
            raise ValueError("The witness side must be row or column")
        if tuple(sorted(self.blocks, key=lambda block: block.indices[0])) != self.blocks:
            raise ValueError("Blocks must be ordered by their least-index roots")
        indices = [i for block in self.blocks for i in block.indices]
        if len(set(indices)) != len(indices) or any(not 0 <= i < n for i in indices):
            raise ValueError("Block supports must be disjoint and within the matrix")
        if sum(len(block.indices) - 1 for block in self.blocks) != k:
            raise ValueError("The witness must have the specified defect")

    def column_mass(self, p: Fraction) -> Fraction:
        return prod((block.mass(p) for block in self.blocks), start=Fraction(1))


@dataclass(frozen=True, order=True)
class BlockType:
    size: int
    negative: int

    def mass(self, p: Fraction) -> Fraction:
        a, b = self.size - self.negative, self.negative
        q = 1 - p
        return p**a * q**b + p**b * q**a


@dataclass(frozen=True)
class WitnessShape:
    blocks: tuple[BlockType, ...]
    label_count: int
    column_mass: Fraction
    weight: Fraction


def _shapes(n: int, k: int) -> Iterator[tuple[BlockType, ...]]:
    types = tuple(BlockType(s, b) for s in range(2, min(k + 1, n) + 1)
                  for b in range(s))

    def visit(start: int, left: int, used: int,
              chosen: tuple[BlockType, ...]) -> Iterator[tuple[BlockType, ...]]:
        if left == 0:
            yield chosen
            return
        for index in range(start, len(types)):
            block = types[index]
            if block.size - 1 <= left and used + block.size <= n:
                yield from visit(index, left - block.size + 1, used + block.size,
                                 chosen + (block,))

    yield from visit(0, k, 0, ())


def _shape_label_count(n: int, blocks: tuple[BlockType, ...]) -> int:
    """Canonical labels on one side, including the orientation choices."""
    used = sum(block.size for block in blocks)
    numerator = prod(range(n - used + 1, n + 1))
    denominator = prod(factorial(block.size) for block in blocks)
    denominator *= prod(factorial(count) for count in Counter(blocks).values())
    quotient, remainder = divmod(numerator, denominator)
    assert remainder == 0
    return quotient * prod(comb(block.size - 1, block.negative) for block in blocks)


class _RationalChoice:
    def __init__(self, weights: Sequence[Fraction]):
        if not weights or any(weight <= 0 for weight in weights):
            raise ValueError("Choice weights must be positive")
        denominator = lcm(*(weight.denominator for weight in weights))
        integers = [weight.numerator * (denominator // weight.denominator)
                    for weight in weights]
        self.cumulative = tuple(accumulate(integers))

    def draw(self, rng: random.Random) -> int:
        return bisect_right(self.cumulative, rng.randrange(self.cumulative[-1]))


def _bernoulli(p: Fraction, rng: random.Random) -> int:
    return 1 if rng.randrange(p.denominator) < p.numerator else -1


def witness_holds(matrix: Sequence[Sequence[int]], witness: CopyWitness) -> bool:
    values = _matrix(matrix)
    lines = values if witness.side == "row" else tuple(zip(*values))
    return all(all(lines[i][j] == sign * lines[block.indices[0]][j]
                   for i, sign in zip(block.indices, block.signs)
                   for j in range(len(values))) for block in witness.blocks)


@lru_cache(maxsize=None)
def near_diagonal_stirling(size: int, degree: int) -> tuple[int, ...]:
    """Entry d is S(size, size-d), truncated at the requested degree."""
    if size < 0 or degree < 0:
        raise ValueError("Size and degree must be nonnegative")
    values = [1] + [0] * degree
    for count in range(1, size + 1):
        old = values
        values = [1] + [0] * degree
        for d in range(1, min(degree, count - 1) + 1):
            values[d] = old[d] + (count - d) * old[d - 1]
    return tuple(values)


def _line_multiplicity(lines: Sequence[Sequence[int]], k: int) -> int:
    classes = Counter(tuple(value * line[0] for value in line) for line in lines)
    coefficients = [1] + [0] * k
    for size in classes.values():
        factor = near_diagonal_stirling(size, k)
        coefficients = [sum(coefficients[d - j] * factor[j] for j in range(d + 1))
                        for d in range(k + 1)]
    return coefficients[k]


def count_copy_witnesses(matrix: Sequence[Sequence[int]], k: int) -> int:
    """Count canonical level-k witnesses on both sides, exactly."""
    values = _matrix(matrix)
    if not 0 <= k < len(values):
        raise ValueError("Require 0 <= k < matrix size")
    return _line_multiplicity(values, k) + _line_multiplicity(tuple(zip(*values)), k)


@dataclass(frozen=True)
class AcceptedSample:
    matrix: Matrix
    witness: CopyWitness
    multiplicity: int
    attempts: int


class PlantedCopySampler:
    """Prepare the finite block-type distribution for fixed n, k and p.

    sample_planted has the count-biased law Q. sample_conditioned has the
    exact law conditioned on the existence of a canonical copy witness U.
    Near fairness, for each fixed k >= 2, the formal theorem compares this law to the
    corank-conditioned law and gives exponentially high acceptance.
    """

    def __init__(self, n: int, k: int, p: Fraction = Fraction(1, 2)):
        if not isinstance(n, int) or not isinstance(k, int) or not 1 <= k < n:
            raise ValueError("Require integers 1 <= k < n")
        if isinstance(p, float):
            raise TypeError("Pass an exact Fraction, integer, or fraction string")
        self.n, self.k, self.p = n, k, Fraction(p)
        if not 0 < self.p < 1:
            raise ValueError("Require 0 < p < 1")
        shapes = []
        for blocks in _shapes(n, k):
            count = _shape_label_count(n, blocks)
            mass = prod((block.mass(self.p) for block in blocks), start=Fraction(1))
            shapes.append(WitnessShape(blocks, count, mass, count * mass**n))
        self.shapes = tuple(shapes)
        self.one_side_moment = sum((shape.weight for shape in shapes), Fraction(0))
        self.first_moment = 2 * self.one_side_moment
        self._choice = _RationalChoice([shape.weight for shape in shapes])

    def sample_witness(self, rng: random.Random | None = None) -> CopyWitness:
        rng = rng if rng is not None else random.SystemRandom()
        shape = self.shapes[self._choice.draw(rng)]
        placement = rng.sample(range(self.n), sum(block.size for block in shape.blocks))
        offset, blocks = 0, []
        for kind in shape.blocks:
            indices = tuple(sorted(placement[offset:offset + kind.size]))
            offset += kind.size
            negative = set(rng.sample(indices[1:], kind.negative))
            signs = tuple(-1 if i in negative else 1 for i in indices)
            blocks.append(SignedBlock(indices, signs))
        blocks.sort(key=lambda block: block.indices[0])
        side = "row" if rng.randrange(2) == 0 else "column"
        return CopyWitness(side, tuple(blocks))

    def sample_component(self, witness: CopyWitness,
                         rng: random.Random | None = None) -> Matrix:
        rng = rng if rng is not None else random.SystemRandom()
        witness.validate(self.n, self.k)
        values = [[0] * self.n for _ in range(self.n)]
        used = {i for block in witness.blocks for i in block.indices}
        for i in range(self.n):
            if i not in used:
                values[i] = [_bernoulli(self.p, rng) for _ in range(self.n)]
        for block in witness.blocks:
            a, b = len(block.indices) - block.negative, block.negative
            theta = self.p**a * (1 - self.p)**b / block.mass(self.p)
            prototype = [_bernoulli(theta, rng) for _ in range(self.n)]
            for i, sign in zip(block.indices, block.signs):
                values[i] = [sign * entry for entry in prototype]
        result = tuple(tuple(row) for row in values)
        return result if witness.side == "row" else tuple(zip(*result))

    def sample_planted(self, rng: random.Random | None = None) -> tuple[Matrix, CopyWitness]:
        rng = rng if rng is not None else random.SystemRandom()
        witness = self.sample_witness(rng)
        return self.sample_component(witness, rng), witness

    def sample_conditioned(self, rng: random.Random | None = None,
                           max_attempts: int | None = None) -> AcceptedSample:
        rng = rng if rng is not None else random.SystemRandom()
        if max_attempts is not None and max_attempts < 1:
            raise ValueError("max_attempts must be positive")
        attempts = 0
        while max_attempts is None or attempts < max_attempts:
            attempts += 1
            matrix, witness = self.sample_planted(rng)
            multiplicity = count_copy_witnesses(matrix, self.k)
            assert multiplicity >= 1
            if rng.randrange(multiplicity) == 0:
                return AcceptedSample(matrix, witness, multiplicity, attempts)
        raise RuntimeError("No accepted sample within max_attempts")

    def label_probability(self, witness: CopyWitness) -> Fraction:
        witness.validate(self.n, self.k)
        return witness.column_mass(self.p)**self.n / self.first_moment

    def component_probability(self, matrix: Sequence[Sequence[int]],
                              witness: CopyWitness) -> Fraction:
        """Product of the exact random choices made by sample_component."""
        values = _matrix(matrix)
        if len(values) != self.n:
            raise ValueError("Matrix size does not match the sampler")
        witness.validate(self.n, self.k)
        if not witness_holds(values, witness):
            return Fraction(0)
        lines = values if witness.side == "row" else tuple(zip(*values))
        used = {i for block in witness.blocks for i in block.indices}
        result = prod((self.p if entry == 1 else 1 - self.p
                       for i, line in enumerate(lines) if i not in used for entry in line),
                      start=Fraction(1))
        for block in witness.blocks:
            a, b = len(block.indices) - block.negative, block.negative
            theta = self.p**a * (1 - self.p)**b / block.mass(self.p)
            result *= prod(theta if entry == 1 else 1 - theta
                           for entry in lines[block.indices[0]])
        return result

    def base_probability(self, matrix: Sequence[Sequence[int]]) -> Fraction:
        values = _matrix(matrix)
        if len(values) != self.n:
            raise ValueError("Matrix size does not match the sampler")
        positive = sum(entry == 1 for row in values for entry in row)
        return self.p**positive * (1 - self.p)**(self.n**2 - positive)


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--n", type=int, required=True)
    parser.add_argument("--k", type=int, required=True)
    parser.add_argument("--p", default="1/2")
    parser.add_argument("--samples", type=int, default=1)
    parser.add_argument("--seed", type=int)
    parser.add_argument("--max-attempts", type=int)
    args = parser.parse_args()
    if args.samples < 1:
        parser.error("--samples must be positive")
    sampler = PlantedCopySampler(args.n, args.k, Fraction(args.p))
    rng = random.Random(args.seed) if args.seed is not None else random.SystemRandom()
    samples = [sampler.sample_conditioned(rng, args.max_attempts)
               for _ in range(args.samples)]
    print(json.dumps({"conditioning_event": "at least one canonical level-k copy witness",
                      "n": sampler.n, "k": sampler.k, "p": str(sampler.p),
                      "first_moment": str(sampler.first_moment),
                      "shape_count": len(sampler.shapes),
                      "samples": [{"matrix": result.matrix,
                                   "multiplicity": result.multiplicity,
                                   "attempts": result.attempts}
                                  for result in samples]}, indent=2))


if __name__ == "__main__":
    main()
