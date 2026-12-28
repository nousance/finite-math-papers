"""Examples missed by the vanishing-minor event of Paper 8, Theorem 14.1."""

from __future__ import annotations

import argparse
import json


SEED = tuple(bytes(map(int, row)) for row in (
    "11100000000111",
    "10001001110100",
    "10100010011010",
    "00010111101000",
    "01001110001001",
    "00011101100010",
    "00111010000101",
    "01010100011100",
    "01010100110001",
    "01100001110010",
    "00111001001001",
    "11000011000011",
    "10100100010110",
    "10001010101100",
))


def square_case(s: int) -> tuple[list[bytes], list[int]]:
    """Return the order 14(7s+1) table and a generator of both kernels."""
    if type(s) is not int or s < 0:
        raise ValueError("s must be a nonnegative integer")
    blocks = 7 * s + 1
    d = len(SEED)
    rows = [
        bytearray().join(
            row if j == i else bytes([int(2 <= (j - i) % blocks <= 3 * s + 1)]) * d
            for j in range(blocks)
        )
        for i in range(blocks) for row in SEED
    ]
    # Row and column indices here are zero-based. Each rectangle is used once.
    for start in range(0, d * (blocks - 1), d):
        for a, b in ((0, 0), (0, 1), (1, 0), (1, 1)):
            for r in ((0, 1), (7, 12))[a]:
                for c in ((0, 11), (5, 9))[b]:
                    row = rows[start + d * a + r]
                    j = start + d * b + c
                    if row[j] != (a == b):
                        raise ArithmeticError("invalid rectangle")
                    row[j] ^= 1
    y = [(-2)**i * x for i in range(blocks) for x in range(-13, 14, 2)]
    return list(map(bytes, rows)), y


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("s", type=int, help="nonnegative size parameter")
    args = parser.parse_args()
    table, vector = square_case(args.s)
    print(json.dumps({
        "rows": ["".join(map(str, row)) for row in table],
        "null_vector": vector,
    }, indent=2))
