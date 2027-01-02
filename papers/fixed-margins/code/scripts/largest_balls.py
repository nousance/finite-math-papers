"""Construct regular centers and check constants for large rank balls.

All outputs are JSON. Use --rows to include bit strings for line_fibers.py.
"""

from __future__ import annotations

import argparse
from fractions import Fraction
import json
from math import comb, isqrt


def crossing_bounds(u: Fraction) -> tuple[Fraction, Fraction]:
    """Enclose the sign test for the asymmetric minus balanced exponent."""
    if not 0 < u < 1:
        raise ValueError("u must lie strictly between zero and one")
    w = u * (1 - u)
    terms = 50
    # Enclose both positive series by adding geometric tails.
    c = sum(
        (1 - Fraction(1, 2**(j-1))) * w**(j-2) / (j * (j-1))
        for j in range(2, terms+2)
    )
    c_hi = c + w**terms / (1 - w)
    log2 = 2 * sum(Fraction(1, (2*j+1) * 3**(2*j+1)) for j in range(terms))
    log2_hi = log2 + Fraction(2, 3**(2*terms+1)) / (1 - Fraction(1, 9))
    arg = 2 + 2*u*u
    scale = 10**30
    root = Fraction(isqrt((arg.numerator * scale**2) // arg.denominator), scale)
    root_hi = root + Fraction(1, scale)
    return log2 / (1 + u + root_hi) - u*c_hi, log2_hi / (1 + u + root) - u*c


def crossing() -> dict:
    """Verify the strict rational brackets even with assertions disabled."""
    u = ["0.71873817467681649771", "0.71873817467681649772"]
    p = ["0.39736395685219816667", "0.39736395685219816668"]
    a, b = map(Fraction, u)
    low, high = map(Fraction, p)
    if not crossing_bounds(a)[0] > 0 > crossing_bounds(b)[1]:
        raise ArithmeticError("failed to bracket the sign change")
    if not low < 1 / (2 + b*b) < 1 / (2 + a*a) < high:
        raise ArithmeticError("failed to enclose the crossing density")
    return {
        "u_interval": u,
        "density_interval": p,
        "note": "Leading exponents for 1/3 < d/n < 1/2. Balanced wins below, asymmetric above.",
    }


def _check_degree(n: int, d: int) -> None:
    if type(n) is not int or type(d) is not int or not 1 <= d <= n//2:
        raise ValueError("use integer n, d with 1 <= d <= n/2")


def _block_count(n: int, d: int) -> int:
    # Leave room for a d-regular remainder if d does not divide n.
    return n//d if n % d == 0 else n//d - 1


def block_center(n: int, d: int) -> list[bytes]:
    """All-one diagonal blocks of side d, then a cyclic remainder if needed."""
    _check_degree(n, d)
    end = d * _block_count(n, d)
    rows = []
    for i in range(n):
        row = bytearray(n)
        if i < end:
            start = i - i % d
            row[start:start+d] = b"\x01" * d
        else:
            for j in range(d):
                row[end + (i-end+j) % (n-end)] = 1
        rows.append(bytes(row))
    return rows


def half_center(n: int, k: int = 0) -> list[bytes]:
    """Toggle a balanced k-by-2 rectangle of the two-block center X0."""
    if type(n) is not int or n < 2 or n % 2:
        raise ValueError("n must be positive and even")
    if type(k) is not int or k not in (0, 2, 4) or k > n:
        raise ValueError("choose X0, X2 or X4 with k <= n")
    d = n//2
    rows = block_center(n, d)
    for start in (0, d):
        for i in range(start, start+k//2):
            row = bytearray(rows[i])
            row[0] ^= 1
            row[d] ^= 1
            rows[i] = bytes(row)
    return rows


def half_ratios(r: int) -> dict[str, Fraction]:
    """Limiting ball sizes relative to X0 for fixed positive radius r."""
    if type(r) is not int or r < 1:
        raise ValueError("radius must be a positive integer")
    m = r + 1
    return {
        "X0": Fraction(1),
        "X2": Fraction(r**2 + 11*r + 16, 16*m**2),
        "X4": Fraction(2*r**4 + 83*r**3 + 642*r**2 + 1193*r + 512, 512*m**4),
    }


def endpoint_sizes(n: int, d: int, name: str) -> tuple[int, int]:
    """Floor each real endpoint capacity, with the same sizes on both sides."""
    _check_degree(n, d)
    if 3*d < n or name not in ("balanced", "asymmetric"):
        raise ValueError("choose balanced or asymmetric with n/3 <= d <= n/2")
    if 2*d == n:
        return d, d
    q, z = n-d, n-2*d
    # For positive a, ceil(sqrt(a/b)) = 1 + isqrt((a-1)//b).
    if name == "balanced":
        x = q - 1 - isqrt((q*z-1)//2)
        return x, x
    return d, q - 1 - isqrt(d*z-1)


def checkerboard(n: int, d: int, x: int, y: int) -> list[bytes]:
    """Mark classes of sizes x,y on both sides, with zeros on equal signs."""
    _check_degree(n, d)
    if type(x) is not int or type(y) is not int or not (1 <= x <= d and 1 <= y <= d):
        raise ValueError("both class sizes must lie between 1 and d")
    q = n - d
    if (q-x)**2 + (q-y)**2 < q*(q-d):
        raise ValueError("not enough zeros for a regular completion")
    size = x + y
    rows = [bytearray(n) for _ in range(n)]
    for i in range(x):
        rows[i][x:size] = b"\x01" * y
    for i in range(x, size):
        rows[i][:x] = b"\x01" * x

    # Cycle through the remaining columns. Mirroring the first size rows
    # balances the remaining row demands. Continue the cycle in the corner.
    j = size
    for i, row in enumerate(rows):
        need = d - sum(row)
        if not 0 <= need <= n-size:
            raise ArithmeticError("invalid corner demand")
        for _ in range(need):
            row[j] = 1
            if i < size:
                rows[j][i] = 1
            j = size if j + 1 == n else j + 1
    return list(map(bytes, rows))


def rank_one_bounds(n: int, d: int) -> dict:
    """Count guaranteed nontrivial moves and bound the maximum ball size."""
    _check_degree(n, d)
    constructions = {}
    if n <= 3*d:
        for name in ("balanced", "asymmetric"):
            x, y = endpoint_sizes(n, d, name)
            constructions[name] = {"sizes": [x, y], "guaranteed_moves": (comb(x+y, x)-1)**2}
    per_pair = (comb(2*d, d) - 1)**2
    t = _block_count(n, d)
    if t >= 2:
        constructions["blocks"] = {
            "full_blocks": t,
            "remainder": n - t*d,
            "guaranteed_moves": comb(t, 2) * per_pair,
        }
    return {
        "n": n, "d": d, "radius": 1,
        "constructions": constructions,
        "maximum_ball_lower": 1 + max(c["guaranteed_moves"] for c in constructions.values()),
        "maximum_ball_upper": 1 + n*(n-d)*per_pair // (2*d*d),
    }


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    commands = parser.add_subparsers(dest="command", required=True)
    commands.add_parser("crossing", help="certify the leading-exponent crossover")
    half = commands.add_parser("half", help="fixed-radius limits at d = n/2")
    half.add_argument("n", type=int, help="positive even order")
    half.add_argument("--radius", type=int, default=1, help="fixed positive radius (default 1)")
    half.add_argument("--rows", choices=("X0", "X2", "X4"), help="include this center")
    one = commands.add_parser("rank-one", help="finite bounds and constructions for 1 <= d <= n/2")
    one.add_argument("n", type=int, help="order")
    one.add_argument("d", type=int, help="common line sum")
    one.add_argument(
        "--rows", choices=("balanced", "asymmetric", "blocks"),
        help="endpoints require n <= 3d, blocks require n >= 3d or n = 2d",
    )
    args = parser.parse_args()
    table = None
    try:
        if args.command == "crossing":
            result = crossing()
        elif args.command == "half":
            if args.n < 2 or args.n % 2:
                parser.error("n must be positive and even")
            ratios = half_ratios(args.radius)
            result = {
                "n": args.n, "d": args.n//2, "radius": args.radius,
                "limiting_ratios_to_X0": {name: str(v) for name, v in ratios.items()},
                "note": "Ratios and ordering are asymptotic for fixed radius as even n grows.",
            }
            if args.rows:
                table = half_center(args.n, int(args.rows[1:]))
        else:
            result = rank_one_bounds(args.n, args.d)
            available = result["constructions"]
            if args.rows:
                if args.rows not in available:
                    parser.error("for these margins choose --rows " + " or ".join(available))
                if args.rows == "blocks":
                    table = block_center(args.n, args.d)
                else:
                    table = checkerboard(args.n, args.d, *available[args.rows]["sizes"])
        if table is not None:
            result["center"] = args.rows
            result["rows"] = ["".join(map(str, row)) for row in table]
        print(json.dumps(result, indent=2))
    except ValueError as error:
        parser.error(str(error))


if __name__ == "__main__":
    main()
