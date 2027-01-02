#!/usr/bin/env python3
"""The two percentages in the introduction of the counting companion.

A sign matrix of real rank 7 with a row types and b column types comes from one of the
C_6(a-1,b-1) basic zero-one matrices of rank 6, and there are S(m,a) S(n,b) ways to spread the
types over the rows and columns. S(m,a) is the number of surjections divided by a!. The program
takes the share of min(a,b) = 8 among min(a,b) >= 8, once with surjections and once with all
a^m maps in their place. All arithmetic is exact.

    python3 surjections.py [M [G]]        an M x (M+G) matrix, 18 and 0 if not given
"""
import sys
from fractions import Fraction
from math import comb, factorial
from pathlib import Path

table = {}
for line in (Path(__file__).parent / "next_coefficients.txt").read_text().splitlines():
    d, i, j, count = map(int, line.split())
    assert d == 6
    table[i, j] = table[j, i] = count


def surjections(n, a):
    return sum((-1)**(a-k) * comb(a, k) * k**n for k in range(a+1))


def share(m, n, maps):
    rows = {i: Fraction(maps(m, i+1), factorial(i+1)) for i, _ in table}
    columns = {i: Fraction(maps(n, i+1), factorial(i+1)) for i, _ in table}
    weight = {t: c * rows[t[0]] * columns[t[1]] for t, c in table.items() if min(t) >= 7}
    return sum(w for t, w in weight.items() if min(t) == 7) / sum(weight.values())


m, g = ([int(x) for x in sys.argv[1:]] + [18, 0][len(sys.argv)-1:])[:2]
for name, maps in (("exact", surjections), ("all maps", lambda n, a: a**n)):
    print(f"{m} x {m+g}, {name}: {float(share(m, m+g, maps)):.6f}")
