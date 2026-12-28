"""Tests for prescribed counts, including direct brute force on actual orders."""

import json
from itertools import product
from random import Random
import unittest

import construct_order as make
from order_windows import cap, compressed
from orders import block, meeting
from section_count import count_section
from verify_order import _level_count, decimal, neighbourhoods, section, verify
from window_ranges import RATES, bound, certificate, large_plan


class TestConstruction(unittest.TestCase):
    def roundtrip(self, n, y):
        frame = json.loads(json.dumps(make.construct(n, y)))
        self.assertEqual(verify(frame), (n, y))
        return frame

    def test_literal_orders(self):
        for n in range(1, 11):
            for y in range(n + 1, 2 ** n + 1):
                z = y.bit_length() - 1
                if z + min(cap(z), y.bit_count() - 1) > n:
                    continue
                frame = self.roundtrip(n, y)
                self.check_order(frame, n, y)

    def check_order(self, frame, n, y):
        down = neighbourhoods(frame)
        self.assertEqual(len(down), n)
        self.assertEqual(len(set(down)), n)  # T0
        for i, mask in enumerate(down):
            self.assertTrue(mask & (1 << i))
            for j, lower in enumerate(down):
                if mask >> j & 1:
                    self.assertEqual(lower & ~mask, 0)
        # Each union of minimal neighbourhoods is open. Every open set
        # is a union of these, including the empty union.
        opens = {0}
        for mask in down:
            opens |= {s | mask for s in opens}
        self.assertEqual(len(opens), y)
        self.assertEqual(count_section(n, section(down)), y)

    def test_both_sides_and_repeated_masks(self):
        frame = {
            "core": 4,
            "negative": [["1", "3"], ["7", "b"]],
            "positive": [{"prefix": 1, "repeat": 2}, ["b", "d", "b"]],
        }
        self.check_order(frame, *verify(frame))

    def test_all_local_point_counts(self):
        for w in range(11):
            for v in range(1 << w):
                weight = v.bit_count()
                for points in range(min(weight, cap(w)), weight + 1):
                    levels = list(compressed(w, v, points, 3))
                    self.assertEqual(sum(map(len, levels)), points)
                    self.assertEqual(sum(map(meeting, levels)), v << 3)
                    previous = 7
                    for masks in levels:
                        for mask in masks:
                            self.assertLess(mask, 1 << (w + 3))
                            self.assertEqual(previous & mask, previous)
                        previous = 0
                        for mask in masks:
                            previous |= mask

    def test_window_junctions(self):
        for w in range(9, 51):
            words = [507, 1019, 510, 0, 511]
            for first in words:
                v = ((1 << w) - 1) & (first | (((1 << w) - 1) << 10))
                for k in range(min(v.bit_count(), cap(w)), v.bit_count() + 1):
                    levels = list(compressed(w, v, k))
                    self.assertEqual(sum(map(len, levels)), k)
                    self.assertEqual(sum(map(meeting, levels)), v)

    def test_bit_placement(self):
        rng = Random(8192)
        for ell, t, g in ((1, 1, 0), (2, 3, 1), (3, 1, 2), (4, 3, 2), (5, 2, 3), (6, 1, 3)):
            place = t * (2 * g + 3) - 1
            for _ in range(5):
                target = rng.getrandbits((t << ell) + place)
                data, bonus = make.encode(ell, t, g, target)
                bits = [(d >> i) & 1 for d in data for i in range(t)]
                masks = block(0, ell, t, g, bits)
                self.assertEqual(meeting(masks), make._baseline(ell, t, g) + bonus)
                self.assertEqual((bonus ^ target) & (((1 << (t << ell)) - 1) << place), 0)

    def test_independent_count(self):
        for core in range(4):
            for m in range(1, 5):
                for masks in product(range(1 << core), repeat=m):
                    self.assertEqual(_level_count(masks), meeting(masks))

    def test_weighted_count(self):
        # Give each of a variable number of points two private exclusions.
        # Other columns can occur with arbitrary gaps or in every mask.
        rng = Random(56789)
        for first in (2, 3, 6, 10, 12):
            for _ in range(5):
                masks = []
                for i in range(12):
                    mask = (1 << 48) - 1
                    for j in range(11):
                        if rng.randrange(2):
                            mask ^= 1 << (4 * j + 2)
                    if i < first:
                        mask ^= 3 << (4 * i)
                    masks.append(mask)
                self.assertEqual(_level_count(masks), meeting(masks))
        self.assertEqual(_level_count([(1 << 26) - 1 - (3 << (2 * i)) for i in range(13)]),
                         5 ** 13 - 2 ** 26)

    def test_constructor_boundaries(self):
        for n in (10, 215, 216, 356, 357, 468, 512, 515, 1024, 1153, 1253, 2048):
            e = bound(n) + 1
            self.roundtrip(n, 2 ** e - 1)
            self.roundtrip(n, n + 1)
            self.roundtrip(n, 2 ** n)
        self.roundtrip(515, 10 ** 116 + 2026)
        self.roundtrip(1153, 10 ** 300 + 2026)
        self.roundtrip(512, (1 << 411) + (1 << 406) - 1)

    def test_power_sum_above_binary_weight(self):
        for core in range(1, 9):
            for y in range(1 << core, min(1 << (core + 1), (1 << core) + 21)):
                for n in {2 * core + 1, y - 1}:
                    if y > n:
                        self.roundtrip(n, y)

    def test_rate_transitions(self):
        for n, _, _ in RATES[1:]:
            for m in (n, n - 1):
                z = bound(m)
                if z + cap(z) > m:
                    self.assertTrue(certificate(make.find_plan(m, z), m, z))

    def test_large_schedule(self):
        for n in (131073, 200000, 262144, 262145, 524288, 524289):
            for z in (n // 2 + 1, 199 * n // 200):
                plan = large_plan(n, z)
                self.assertLessEqual(max(t for _, t, _ in plan.blocks), 5)
                self.assertTrue(certificate(plan, n, z))

    def test_bad_counts_and_inputs(self):
        for n, y in [(0, 1), (6, 6), (9, 513), (3, 7), (True, 2), (1, True)]:
            with self.assertRaises(ValueError):
                make.construct(n, y)
        for level in [[], ["10"], ["-1"], ["xz"], {"prefix": True, "repeat": 1},
                      {"prefix": 4, "repeat": 0}, {"prefix": 5, "repeat": 1}]:
            with self.assertRaises(ValueError):
                verify({"core": 4, "positive": [level], "negative": []})
        with self.assertRaises(ValueError):
            verify({"core": 4, "negative": [["3"], ["1"]], "positive": []})

    def test_count_formats(self):
        self.assertEqual(make.as_number("0xf1"), 241)
        self.assertEqual(make.as_number("0b100"), 4)
        self.assertEqual(make.as_number("2^80-1"), 2 ** 80 - 1)
        self.assertEqual(make.as_number("10^300+2026"), 10 ** 300 + 2026)
        text = "1357924680" * 900
        self.assertEqual(decimal(make.as_number(text)), text)


if __name__ == "__main__":
    unittest.main()
