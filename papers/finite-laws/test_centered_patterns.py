"""Small exact checks against explicitly enumerated rational subspaces."""

from fractions import Fraction as Q
from itertools import combinations, product
from math import prod
from random import Random
import unittest
from unittest.mock import patch

import centered_patterns as cp
from centered_patterns import CenteredPatterns


def coefficients(law):
    ratios = {x / y for x, y in product(law, repeat=2) if x and y}
    mixed = set()
    for (x, y, z), (u, v, w) in combinations(product(law, repeat=3), 2):
        det = x * v - y * u
        if det:
            a, b = (z * v - w * y) / det, (w * x - z * u) / det
            if a and b:
                mixed.add((a, b))
    return ratios, mixed


def rref(rows):
    """Unique key for a space, independent of the chosen generators."""
    rows = list(rows)
    i = 0
    for j in range(len(rows[0])):
        pivot = next((k for k in range(i, len(rows)) if rows[k][j]), None)
        if pivot is None:
            continue
        rows[i], rows[pivot] = rows[pivot], rows[i]
        rows[i] = tuple(x / rows[i][j] for x in rows[i])
        for k, row in enumerate(rows):
            if k != i and row[j]:
                rows[k] = tuple(x - row[j] * y for x, y in zip(row, rows[i]))
        i += 1
    return tuple(rows)


def enumerate_spaces(m, r, law, ratios, mixed):
    """Try every anchor subset and center. Deduplicate by ambient row space."""
    spaces = {}
    witnesses = set()
    for anchors in combinations(range(m), r):
        for center in anchors:
            options = []
            for j in range(m):
                if j in anchors:
                    options.append([(j, 0, 1)])
                    continue
                choices = [None]
                for i in anchors:
                    if i < j:
                        choices.extend((i, 0, b) for b in ratios)
                        if i != center:
                            choices.extend((i, a, b) for a, b in mixed)
                options.append(choices)
            for forms in product(*options):
                arms = {f[0] for f in forms if f and f[1]}
                if len(arms) == 1 and center > min(arms):
                    continue
                witnesses.add((center if arms else None, forms))
                basis = [
                    tuple(Q(0) if not f else Q((center == i) * f[1] + (f[0] == i) * f[2])
                          for f in forms)
                    for i in anchors
                ]
                key = rref(basis)
                if key in spaces:
                    continue
                # Anchor coordinates occur literally, so these inputs exhaust
                # all vectors with nonzero probability under the product law.
                mass = Q(0)
                for values in product(law, repeat=r):
                    vector = (sum(x * y for x, y in zip(values, col)) for col in zip(*basis))
                    mass += prod(law.get(x, 0) for x in vector)
                spaces[key] = min(2, len(arms)), mass
    return spaces, witnesses


BINARY = {Q(0): Q(4, 5), Q(1): Q(1, 5)}
SIGNED = {Q(-1): Q(1, 2), Q(1): Q(1, 2)}
TERNARY = {Q(-1): Q(1, 2), Q(0): Q(1, 3), Q(1): Q(1, 6)}
SPARSE = {Q(-1, 2): Q(0), Q(0): Q(2, 5), Q(3, 2): Q(3, 5)}


class Branch(Exception):
    """The next unresolved finite random choice in the drawing program."""


class ExactChoices:
    """Supply a deterministic prefix, then branch over its next choice."""

    def __init__(self, prefix):
        self.prefix = iter(prefix)

    def pick(self, options):
        try:
            return next(self.prefix)
        except StopIteration:
            raise Branch([(x, weight) for x, weight in options if weight]) from None

    def randrange(self, size):
        # Only orientation uses this after substituting the weighted picker.
        return self.pick((i, 1) for i in range(size))

    def sample(self, labels, size):
        # The implementation uses only the subset, never its order.
        return self.pick((subset, 1) for subset in combinations(labels, size))

    def shuffle(self, items):
        from itertools import permutations
        items[:] = self.pick((seq, 1) for seq in sorted(set(permutations(items))))


def draw_distribution(model):
    mass = {}
    todo = [((), Q(1))]
    with patch.object(cp, "pick", ExactChoices.pick):
        while todo:
            prefix, probability = todo.pop()
            try:
                table, witness = model.draw(ExactChoices(prefix))
            except Branch as branch:
                choices, = branch.args
                total = sum(weight for _, weight in choices)
                for value, weight in choices:
                    todo.append((prefix + (value,), probability * Q(weight, total)))
            else:
                incidence = (table, witness)
                mass[incidence] = mass.get(incidence, Q(0)) + probability
    return mass


class TestCenteredPatterns(unittest.TestCase):
    def test_ticket_boundaries(self):
        class Ticket:
            def __init__(self, ticket):
                self.ticket = ticket

            def randrange(self, stop):
                if stop != 7:
                    raise AssertionError(stop)
                return self.ticket

        choices = [(2, 0), (3, 2), (5, 4), (7, 0), (11, 1)]
        self.assertEqual([cp.pick(Ticket(i), iter(choices)) for i in range(7)],
                         [3, 3, 5, 5, 5, 5, 11])

    def test_exact_incidence_law(self):
        # Compare probabilities of every (table, oriented witness), including
        # tables with multiple witnesses, before the witnesses are forgotten.
        model = CenteredPatterns(3, 3, 1, BINARY)
        _, witnesses = enumerate_spaces(3, 2, BINARY, *coefficients(BINARY))
        target = {}
        for center, forms in witnesses:
            free = [i for i, f in enumerate(forms) if f and f[0] == i]
            for bits in product(BINARY, repeat=6):
                rows = [[Q(0)] * 3 for _ in range(3)]
                for i, j in enumerate(free):
                    rows[j] = bits[3*i:3*i+3]
                x = rows[center] if center is not None else [Q(0)] * 3
                for i, f in enumerate(forms):
                    if f:
                        j, a, b = f
                        rows[i] = [a * u + b * v for u, v in zip(x, rows[j])]
                weight = prod(BINARY.get(v, 0) for row in rows for v in row)
                if not weight:
                    continue
                for transposed in (False, True):
                    table = tuple(zip(*rows)) if transposed else tuple(map(tuple, rows))
                    target[table, cp.Witness(transposed, center, forms)] = weight / model.expected()
        self.assertEqual(sum(target.values()), 1)
        self.assertEqual(draw_distribution(model), target)

    def test_counts_and_draws(self):
        cases = [
            (3, 4, 2, SPARSE),    # rank one
            (3, 3, 1, SPARSE),    # zero-weight letter adds coefficients
            (4, 4, 2, TERNARY),   # repeated outputs in the same arm
            (4, 5, 1, SIGNED),    # no mixed coefficients
            (5, 5, 2, BINARY),    # two mixed arms, center may be last
            (6, 7, 3, BINARY),    # multiple arms and one additional label
        ]
        for m, n, k, law in cases:
            with self.subTest(m=m, n=n, k=k, law=law):
                model = CenteredPatterns(m, n, k, law)
                ratios, mixed = coefficients(law)
                self.assertCountEqual(model.ratios, ratios)
                self.assertCountEqual(model.mixed, mixed)
                spaces, witnesses = enumerate_spaces(m, m - k, law, ratios, mixed)
                self.assertEqual(len(spaces), len(witnesses))
                totals = tuple(sum(p**n for b, p in spaces.values() if b == i) for i in range(3))
                self.assertEqual(model.by_mixed(), totals)
                self.assertIsInstance(model.expected(), Q)
                self.assertEqual(model.expected(), sum(totals) * (2 if m == n else 1))
                self.check_draws(model, m, n, law, witnesses, totals)

    def check_draws(self, model, m, n, law, witnesses, totals):
        rng = Random(7921)
        self.assertEqual(model.sample(Random(79)), model.draw(Random(79))[0])
        observed = set()
        for _ in range(128):
            rows, witness = model.draw(rng)
            self.assertEqual(len(rows), m)
            for row in rows:
                self.assertEqual(len(row), n)
                self.assertTrue(all(law.get(x, 0) for x in row))
            center, forms = witness.center, witness.forms
            self.assertIn((center, forms), witnesses)
            if witness.transposed:
                self.assertEqual(m, n)
                rows = tuple(zip(*rows))
            x = rows[center] if center is not None else (0,) * n
            for row, f in zip(rows, forms):
                if f is None:
                    self.assertFalse(any(row))
                else:
                    i, a, b = f
                    self.assertEqual(row, tuple(a * u + b * v for u, v in zip(x, rows[i])))
            observed.add((witness.transposed, min(2, len({f[0] for f in forms if f and f[1]}))))
        self.assertEqual({t for t, _ in observed}, {False, m == n})
        self.assertEqual({b for _, b in observed}, {i for i, p in enumerate(totals) if p})


if __name__ == "__main__":
    unittest.main()
