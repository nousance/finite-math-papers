"""Audit the paper's worked example by a second exact calculation.

Without arguments, use the packed blocks in memory. With --stream, check
the equation on stdin against the rows, block by block. See the worked example in Paper 7.
"""
import argparse
import sys
from collections import defaultdict
from math import comb, gcd, isqrt, prod

from . import one_equation as e

parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--stream", action="store_true", help="read the exported equation")
args = parser.parse_args()
if not __debug__:
    parser.error("The arithmetic checks require assertions.")
assert (e.K, e.P, e.B, e.M, e.J, e.U, e.REPEATS, e.D) == (
    131072, 17, 36, 8, 15, 46080, 120, 2**85,
)
assert prod(e.MODULI) >= 2**36
assert all(gcd(q, r) == 1 for i, q in enumerate(e.MODULI) for r in e.MODULI[:i])
W = 6 * sum(e.MODULI)
n = 131072 - 256 * 36
m = (n + 17) // 18
unconstrained = n - W - 30 - 240 * 85 - 92160
assert (e.W, e.N, e.LOW_BITS, e.REST) == (W, n, m, unconstrained-m)
print("W, n, m, REST", W, n, m, unconstrained-m)
c, leading, digits, low = e.digits()
assert min(c, *digits, *leading.values(), *low.values()) >= 0 and sum(digits) < c
print("Digit lengths", len(leading), len(digits), len(low))


def binomial_sum(length, mapping):
    k, value, total = 0, 1, 0
    for i, pay in sorted(mapping.items()):
        assert k <= i <= length // 2
        value, remainder = divmod(
            value * prod(range(length-i+1, length-k+1)), prod(range(k+1, i+1)),
        )
        assert not remainder
        total += value * pay
        k = i
    assert value == comb(length, k)
    return total


# Coefficients on and just below the centre of 240 uniform digits.
noise = [0] * 106
for j in range(120):
    top = (120-j) * 2**85 + 119
    value = (-1)**j * comb(240, j) * comb(top, 239)
    for d in range(106):
        noise[d] += value
        value = value * (top-239) // top
        top -= 1
assert min(noise) > 0


def coefficients(h):
    g = 1 << (h.bit_length()-1)
    # Slots 0 through 15 store the constant and first-row bit indicators.
    # Keep both ordinary and second-row-weighted sums.
    # A slot holds at most 2^30 choices with payment at most 16.
    # Hence no carry can cross a 36-bit boundary.
    states = {(0, 0): (1, 1)}
    for j in range(1, 16):
        w = 1 << (j.bit_length()-1)
        for direction in (1, -1):
            new = defaultdict(lambda: (0, 0))
            for (s, t), (raw, paid) in states.items():
                for bit in (0, 1):
                    key = (s + direction*bit*(j-h), (t + direction*bit*w) % (2*g))
                    a, b = new[key]
                    if direction == 1:
                        a += (raw % 2**36) << (36*j) if bit else 0
                        b += (paid % 2**36) << (36*j) if bit else 0
                    elif bit:
                        b += raw
                    new[key] = (a+raw, b+paid)
            states = new
    assert sum(a % 2**36 for a, b in states.values()) == 2**30
    sums = [0]*16
    for (s, t), (_, paid) in states.items():
        if t in (0, g):
            for i in range(16):
                slot = (paid >> (36*i)) % 2**36
                sums[i] += (-1 if i and t else 1) * slot * noise[abs(s)]
    assert [i for i, v in enumerate(sums) if v] == [0, h] and sums[h] > 0
    shift = (h-g) * isqrt(2880**2 * 8 // g)
    pool = comb(92160, 46080-shift) << unconstrained
    return sums[0]*pool, sums[h]*pool


total = (c << n) + (binomial_sum(W, leading) << (n-W)) + binomial_sum(n-m, low)
for h, digit in enumerate(digits, 1):
    a, b = coefficients(h)
    assert (a, b) == e.address(h)
    total += a*c + b*digit
    print(h, "coefficient bit lengths", a.bit_length(), b.bit_length(), "digit bits", digit.bit_length())
assert total == e.X == sum(1 << i for i in range(0, 131073, 2))
print("Exact count verified", total.bit_length())

system = e.build(c, leading, digits, low)
target, blocks = system.pack()
v = sum(system.widths)
assert len(blocks) == len(system.widths)
assert (len(system.rows), v + v.bit_length(), len(blocks)) == (444, 209917, 5540)
assert sum(system.widths[i] for i in set(system.data)) == n
places = [1]
constant = 0
terms = defaultdict(list)
for k, (fixed, row) in enumerate(system.rows):
    constant += fixed * places[k]
    bound = abs(fixed)
    for factor, i in row:
        assert 0 < abs(i) < len(system.widths)
        terms[abs(i)].append((k, factor, i < 0))
        width = system.widths[abs(i)]
        bound += abs(factor) * (2**width - 1 if i < 0 else width)
    places.append(places[k] * (1+bound))
P = places[-1]
assert target == v*P-constant > 0
assert blocks[-1] == (v.bit_length(), 0, P)
largest = 0
for i, (width, a, d) in enumerate(blocks[:-1], 1):
    assert width == system.widths[i]
    for j in {0, width-1}:
        value = P + sum(factor*(places[k] << (j if binary else 0))
                        for k, factor, binary in terms[i])
        assert value == a + (d << j) and 0 < value < 2*P
        largest = max(largest, value)
largest = max(largest, P << (v.bit_length()-1))
print("Rows, v, total weights, blocks", len(system.rows), v, v+v.bit_length(), len(blocks))
print("Radix, largest weight and target bit lengths", P.bit_length(), largest.bit_length(), target.bit_length())
assert (largest.bit_length(), target.bit_length()) == (31860, 31861)
if args.stream:
    dimension, raw_target = next(sys.stdin).split()
    assert int(dimension) == v + v.bit_length()
    assert int(raw_target, 16) == v*P-constant
    for i, (width, a, d) in enumerate(blocks, 1):
        length, offset, step = next(sys.stdin).split()
        assert (int(length), int(offset, 16), int(step, 16)) == (width, a, d), i
    assert next(sys.stdin, None) is None
    print("Verified exported header and all", len(blocks), "blocks")
