#!/usr/bin/env python3
"""Exhaustive small-case comparisons with canonical label enumeration."""
from collections import Counter
from fractions import Fraction as F
from itertools import product
import random
import unittest
from planted_sampler import (CopyWitness, PlantedCopySampler, SignedBlock,
                             count_copy_witnesses, witness_holds)


def partitions(n):
    def visit(i, blocks):
        if i == n:
            yield tuple(tuple(b) for b in blocks)
            return
        for j in range(len(blocks)):
            yield from visit(i + 1, blocks[:j] + [blocks[j] + [i]] + blocks[j + 1:])
        yield from visit(i + 1, blocks + [[i]])
    yield from visit(0, [])


def labels(n, k):
    for partition in partitions(n):
        if n - len(partition) != k:
            continue
        for signs in product((-1, 1), repeat=k):
            offset, blocks = 0, []
            for block in partition:
                if len(block) > 1:
                    d = len(block) - 1
                    blocks.append(SignedBlock(block, (1,) + signs[offset:offset + d]))
                    offset += d
            for side in ("row", "column"):
                yield CopyWitness(side, tuple(blocks))


def matrices(n, normalize=False):
    prefix = (1,) * n if normalize else ()
    for tail in product((-1, 1), repeat=n * n - len(prefix)):
        entries = prefix + tail
        yield tuple(entries[i * n:(i + 1) * n] for i in range(n))


def rank(matrix):
    rows = [list(map(F, row)) for row in matrix]
    r = 0
    for j in range(len(rows)):
        pivot = next((i for i in range(r, len(rows)) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[r], rows[pivot] = rows[pivot], rows[r]
        a = rows[r][j]
        rows[r] = [v / a for v in rows[r]]
        for i in range(len(rows)):
            if i != r:
                a = rows[i][j]
                rows[i] = [x - a * y for x, y in zip(rows[i], rows[r])]
        r += 1
    return r


class ExactSamplerTests(unittest.TestCase):
    def test_shapes(self):
        for n in range(2, 7):
            for k in range(1, min(n, 4)):
                sampler = PlantedCopySampler(n, k, F(2, 5))
                witnesses = tuple(labels(n, k))
                self.assertEqual(len(witnesses), len(set(witnesses)))
                actual = Counter(tuple(sorted((len(b.indices), b.negative) for b in w.blocks))
                                 for w in witnesses if w.side == "row")
                expected = {tuple((b.size, b.negative) for b in s.blocks): s.label_count
                            for s in sampler.shapes}
                self.assertEqual(actual, expected)
                self.assertEqual(sum(sampler.label_probability(w) for w in witnesses), 1)

    def test_multiplicity(self):
        for n, k in ((2, 1), (3, 1), (3, 2), (4, 2)):
            witnesses = tuple(labels(n, k))
            # Column sign flips preserve multiplicity. Normalized 4x4
            # matrices represent every orbit of all 65,536 sign matrices.
            for matrix in matrices(n, normalize=(n == 4)):
                direct = sum(witness_holds(matrix, w) for w in witnesses)
                self.assertEqual(count_copy_witnesses(matrix, k), direct)

    def test_exact_distribution(self):
        for k, p in product((1, 2), (F(1, 2), F(2, 5))):
            sampler = PlantedCopySampler(3, k, p)
            witnesses = tuple(labels(3, k))
            total, acceptance, union, moment = F(0), F(0), F(0), F(0)
            results = []
            for matrix in matrices(3):
                base = sampler.base_probability(matrix)
                count = sum(witness_holds(matrix, w) for w in witnesses)
                planted = sum(sampler.label_probability(w) * sampler.component_probability(matrix, w)
                              for w in witnesses)
                self.assertEqual(planted, base * count / sampler.first_moment)
                weight = planted / count if count else F(0)
                self.assertEqual(weight, base / sampler.first_moment if count else 0)
                results.append((base, count, weight))
                total += planted
                acceptance += weight
                union += base if count else 0
                moment += base * count
            self.assertEqual(total, 1)
            self.assertEqual(moment, sampler.first_moment)
            self.assertEqual(acceptance, union / sampler.first_moment)
            for base, count, weight in results:
                self.assertEqual(weight / acceptance, base / union if count else 0)

    def test_target_is_not_full_corank(self):
        axis = (1,) * 6
        columns = [axis] + [(1, -1, b, -b, c, -c) for b, c in product((-1, 1), repeat=2)] + [axis]
        matrix = tuple(zip(*columns))
        self.assertEqual(rank(matrix), 4)
        self.assertEqual(count_copy_witnesses(matrix, 2), 0)

    def test_samples_and_validation(self):
        sampler, rng = PlantedCopySampler(12, 2, F(51, 100)), random.Random(731)
        for _ in range(20):
            result = sampler.sample_conditioned(rng, max_attempts=10000)
            result.witness.validate(12, 2)
            self.assertTrue(witness_holds(result.matrix, result.witness))
            self.assertEqual(result.multiplicity, count_copy_witnesses(result.matrix, 2))
        for n, k, p in ((2, 2, F(1, 2)), (3, 0, F(1, 2)), (3, 1, F(0)), (3, 1, F(1))):
            with self.assertRaises(ValueError):
                PlantedCopySampler(n, k, p)
        with self.assertRaises(TypeError):
            PlantedCopySampler(3, 1, 0.5)


if __name__ == "__main__":
    unittest.main()
