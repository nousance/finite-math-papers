"""Build the one-equation example for Section 10.5 of Paper 7.

Run this file without arguments to construct the equation and check the
prescribed count by exact integer arithmetic. With --emit, also stream the
positive equation in blocks to standard output, writing the summary to
standard error. See hyperplane.md for the format and scope of the check.
"""
import argparse
from collections import Counter
from functools import cache
from math import comb, gcd, isqrt, prod
import sys

K = 1 << 17
X = (1 << (K+2)) // 3
P = K.bit_length() - 1
B = 36
N = K - 256*B
M = 8
J = 2*M - 1
U = 160*B*M
D = 1 << (5*P)
REPEATS = 8*J
LOW_BITS = (2*N + B-1)//B
MODULI = (64, 27, 25, 49, 11, 13, 17, 19)
W = 6 * sum(MODULI)
REST = N - W - 2*(J + 5*P*REPEATS) - 2*U - LOW_BITS


def power(j):
    return 1 << (j.bit_length() - 1)


def offset(h):
    size = power(h)
    return isqrt((80*B)**2 * (M//size)) * (h-size)


@cache
def difference(delta):
    """How many ways can the two sums of uniform digits differ by delta?

    Complement the second row. Extract a coefficient of
    (1-z^D)^(2R) / (1-z)^(2R) by inclusion and exclusion.
    """
    target = REPEATS*(D-1) + delta
    return sum(
        (-1)**j * comb(2*REPEATS, j) * comb(target-j*D+2*REPEATS-1, 2*REPEATS-1)
        for j in range(target//D + 1)
    )


def address(h):
    """Return the coefficient of c and of t_h from this address."""
    size = power(h)
    states = Counter({(0, 0): 1})
    for j in range(1, J+1):
        if j == h:
            continue
        updated = Counter()
        for (s, r), count in states.items():
            for step, ways in ((-1, 1), (0, 2), (1, 1)):
                key = s + (j-h)*step, (r + power(j)*step) % (2*size)
                updated[key] += ways * count
        states = updated
    assert sum(states.values()) == 4**(J-1)

    def matches(residue):
        return sum(
            count * difference(abs(s)) for (s, r), count in states.items()
            if r == residue
        )

    even, odd = matches(0), matches(size)
    assert even > odd
    # Completing the pair at h gives four choices. Complement both rows
    # simultaneously to see that the mean number of ones in row two is J/2.
    unused = REST + LOW_BITS
    spacing = comb(2*U, U+offset(h)) << unused
    return spacing * (4+2*J) * (even+odd), spacing * (even-odd)


def retained(length):
    """Increasing retained positions with binomial coefficients."""
    result = {0: 1}
    value = 1
    next_value = 1 << B
    for i in range(1, length//2 + 1):
        value = value * (length - i + 1) // i
        if value >= next_value:
            result[i] = value
            next_value = value << B
    return result


def digits():
    pairs = [address(h) for h in range(1, J+1)]
    base = (1 << N) + sum(c for c, _ in pairs)
    c, remainder = divmod(X, base)
    assert 1 << (253*B) <= c < 1 << (256*B+1)
    before = base
    recovered = c * base

    def take(divisor):
        nonlocal before, remainder, recovered
        assert 0 < divisor and before <= divisor << (250*B)
        before = divisor
        q, remainder = divmod(remainder, divisor)
        recovered += divisor * q
        return q

    top = {i: take(v << (N-W)) for i, v in reversed(retained(W).items())}
    mid = []
    for _, value in pairs:
        used = before > 1 << (N-LOW_BITS) and value < before
        mid.append(take(value) if used else 0)
    assert before <= 1 << (N-LOW_BITS) and sum(mid) < c
    tail = {i: take(v) for i, v in reversed(retained(N-LOW_BITS).items())}
    assert len(tail) <= LOW_BITS
    assert before == 1 and remainder == 0 and recovered == X
    return c, top, mid, tail


class Equations:
    """The index i denotes the sum of the bits in a block.

    The index -i denotes the unsigned integer in that same block, least
    significant bit first. No block has index zero. Each row stores
    (constant, terms), with every (coefficient, index) on the left.
    """

    def __init__(self):
        self.widths = [0]
        self.rows = []
        self.data = []

    def allocate(self, width=1, *, data=False):
        assert width > 0
        i = len(self.widths)
        self.widths.append(width)
        if data:
            self.data.append(i)
        return i

    def bits(self, length, *, data=False):
        return [self.allocate(data=data) for _ in range(length)]

    def bound(self, terms):
        return sum(
            abs(c) * (self.widths[i] if i > 0 else (1 << self.widths[-i])-1)
            for c, i in terms
        )

    def restrict(self, blocks, flag, active=True):
        """Allow entries only under flag, or only outside it."""
        size = sum(self.widths[i] for i in blocks)
        residue = self.allocate(size.bit_length())
        parts = [(1, i) for i in blocks] + [(1, -residue)]
        if active:
            self.impose(0, parts + [(-size, flag)])
        else:
            self.impose(-size, parts + [(size, flag)])

    def impose(self, constant, terms, flag=None):
        if flag is not None:
            width = (abs(constant)+self.bound(terms)).bit_length()
            extra = self.allocate(width+1)
            constant += 1 << width
            terms = terms + [(-(1 << width), flag), (-1, -extra)]
            self.restrict([extra], flag, active=False)
        self.rows.append((constant, terms))

    def binary(self, constant, terms, length):
        digits = self.bits(length)
        self.impose(constant, terms + [(-(1 << i), bit) for i, bit in enumerate(digits)])
        return digits

    def congruence(self, terms, q, flag):
        shift = self.bound(terms).bit_length()
        quotient = self.allocate(shift+1)
        self.restrict([quotient], flag)
        self.impose(q << shift, terms + [(-q, -quotient)], flag)

    def multiplicity(self, flag, constant, terms):
        width = max(1, (abs(constant)+self.bound(terms)).bit_length())
        z, w = self.allocate(width), self.allocate(width)
        self.restrict([z, w], flag)
        self.impose(constant-1, terms + [(-1, -z), (-1, -w)], flag)

    def square(self, inputs, flag):
        output = self.bits(2*(P+1))
        self.restrict(output, flag)
        for q in MODULI:
            cells = self.bits(q, data=True)
            self.impose(-1, [(1, i) for i in cells], flag)
            for bits, degree in ((inputs, 1), (output, 2)):
                terms = [(pow(2, j, q), i) for j, i in enumerate(bits)]
                terms.extend((-pow(j, degree, q), i) for j, i in enumerate(cells))
                self.congruence(terms, q, flag)
        return output

    def double_product(self, left, right, flag):
        together = self.binary(0, [(1 << j, i) for bits in (left, right)
                                   for j, i in enumerate(bits)], P+1)
        return [
            (sign << j, bit)
            for operand, sign in ((together, 1), (left, -1), (right, -1))
            for j, bit in enumerate(self.square(operand, flag))
        ]

    def pack(self):
        """Combine equations into positive weights, with one final total."""
        offsets = [0] * len(self.widths)
        strides = [0] * len(self.widths)
        constant, radix = 0, 1
        for c, row in self.rows:
            constant += radix * c
            for coefficient, index in row:
                if index > 0:
                    offsets[index] += radix * coefficient
                else:
                    strides[-index] += radix * coefficient
            radix *= 1 + abs(c) + self.bound(row)

        count = sum(self.widths)
        target = radix * count - constant
        blocks = []
        for index, length in enumerate(self.widths[1:], 1):
            offset = offsets[index] + radix
            stride = strides[index]
            first, last = offset+stride, offset+(stride << (length-1))
            assert min(first, last) > 0 and max(first, last) < 2*radix
            blocks.append((length, offset, stride))
        blocks.append((count.bit_length(), 0, radix))
        assert target > 0
        return target, blocks


def build(c, top, mid, tail):
    system = Equations()
    bit = system.allocate
    put = system.impose
    free, leading, middle, low = system.bits(4)
    put(-1, [(1, x) for x in (free, leading, middle, low)])
    system.multiplicity(free, c, [])

    # One flag per group, then a binary position in that group.
    groups = {1 << i: bit() for i in range(M.bit_length())}
    put(0, [(-1, middle)] + [(1, e) for e in groups.values()])
    r_bits = system.bits(P)
    r = [(1 << i, x) for i, x in enumerate(r_bits)]
    put(0, r + [(1, -bit(P))] + [(1-g, e) for g, e in groups.items()])
    h = system.binary(0, r + list(groups.items()), P)
    delta = system.binary(0, [
        (isqrt((80*B)**2 * (M//g)), e) for g, e in groups.items()
    ], P)
    rows = [system.bits(J, data=True) for _ in range(2)]
    entries = [(sign, j, x) for row, sign in zip(rows, (1, -1))
               for j, x in enumerate(row, 1)]
    other = system.binary(J, [(sign, x) for sign, j, x in entries], P)

    start = len(system.data)
    first = system.double_product(h, other, middle)
    second = system.double_product(delta, r_bits, middle)
    cells = system.data[start:]
    assert len(cells) == W

    # Each of the independent uniform variables uses 5P bits. The bits
    # at the same binary place enter every constraint with equal weight.
    noise = [(sign << i, bit(REPEATS, data=True))
             for sign in (1, -1) for i in range(5*P)]
    rhs = [(J << i, x) for i, x in enumerate(h)]
    rhs += [(sign*j, x) for sign, j, x in entries] + noise
    put(0, first + [(-2*a, i) for a, i in rhs], middle)
    put(2*U, second + [(-2, bit(2*U, data=True))], middle)

    # Read T-T' with a fixed offset. For group size 2^i, require
    # bits 0 through i-1 to vanish and read the sign from bit i.
    turns = system.binary(1 << P, [(sign*power(j), x) for sign, j, x in entries], P+1)
    suffix = []
    marked = []
    for i in reversed(range(M.bit_length())):
        flag = groups[1 << i]
        put(-1, [(1, turns[i]), (1, bit())] + [(1, x) for x in suffix])
        marked.append(bit())
        put(0, [(1, turns[i]), (1, flag), (-2, marked[-1]), (-1, bit())])
        tail_flag = bit()
        put(0, [(1, flag), (-1, tail_flag)] + [(1, x) for x in suffix])
        suffix = [tail_flag]
    pos, neg = system.bits(2)
    put(0, [(1, x) for x in marked] + [(-1, neg)])
    put(0, [(1, pos), (1, neg), (-1, middle)])
    for flag, sign in ((pos, 1), (neg, -1)):
        system.multiplicity(flag, c, [(sign*t, x) for t, x in zip(mid, rows[0])])
    system.multiplicity(middle, 1, [(1, x) for x in rows[1]])

    leading_bits = system.bits(len(top))
    put(0, [(-1, leading)] + [(1, x) for x in leading_bits])
    put(0, [(1, x) for x in cells] + [(-i, x) for i, x in zip(top, leading_bits)], leading)
    system.multiplicity(leading, 0, list(zip(top.values(), leading_bits)))

    bit(REST, data=True)
    bulk = list(system.data)
    choices = system.bits(len(tail), data=True)
    put(-1, [(1, x) for x in choices], low)
    put(0, [(1, bit(LOW_BITS-len(choices), data=True))], low)
    put(0, [(1, x) for x in bulk] + [(-i, x) for i, x in zip(tail, choices)], low)
    system.multiplicity(low, 0, list(zip(tail.values(), choices)))
    assert sum(system.widths[i] for i in system.data) == N
    return system


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--emit", action="store_true", help="write the compact equation in hex")
    args = parser.parse_args()
    log = sys.stderr if args.emit else sys.stdout
    if not __debug__:
        parser.error("The arithmetic checks require assertions.")
    assert (1 << P) == K and (1 << K) <= X < (1 << (K+1))
    assert REST > 0 and prod(MODULI) >= 1 << (2*(P+1))
    assert all(gcd(q, r) == 1 for i, q in enumerate(MODULI) for r in MODULI[:i])
    c, top, mid, tail = digits()
    print(f"Recovered the {X.bit_length():,}-bit count exactly.", file=log)
    print(f"Digit positions: {len(top)} leading, {len(mid)} middle, {len(tail)} low.", file=log)
    system = build(c, top, mid, tail)
    target, blocks = system.pack()
    count = sum(n for n, _, _ in blocks)
    largest = max(a + max(d, d << (n-1)) for n, a, d in blocks)
    print(f"Packed {len(system.rows):,} equations on {N:,} data bits.", file=log)
    print(f"{count:,} positive weights in {len(blocks):,} blocks.", file=log)
    print(f"Largest weight {largest.bit_length():,} bits, target {target.bit_length():,} bits.",
          file=log)
    if args.emit:
        print(count, hex(target))
        for length, offset, step in blocks:
            print(length, hex(offset), hex(step))


if __name__ == "__main__":
    main()
