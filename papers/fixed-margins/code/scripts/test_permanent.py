"""Finite coefficient checks for Appendix A of the diagonal companion.

The direct recurrence counts placements with distinct rows and columns in a
matrix whose entries are each replaced by a t by t block scaled by 1/t.
At degree k the coefficient of t^(-j) before restoring n^k/(n)_k must be
the coefficient of z^k in G(z) R_j(z). Integer polynomials suffice here.
"""

import unittest
from collections import Counter, defaultdict
from fractions import Fraction as F
from itertools import product
from math import factorial as fac, prod


def matmul(A, B):
    return [[sum(x * y for x, y in zip(row, col)) for col in zip(*B)] for row in A]


def transpose(A):
    return list(map(list, zip(*A)))


def eye(n):
    return [[int(i == j) for j in range(n)] for i in range(n)]


def inflate_coeff(A, K):
    """Count ordered rook placements on t copies of each row and column.
    Return [t^{-j}] (1/(k! t^k)) times the sum over two injective lists.
    Slot occupancies give independent, polynomial multiplicities in t.
    """
    m, n = len(A), len(A[0])
    placements = {((0,) * m, (0,) * n): [1]}
    ans = [{0: F(1)}]
    for k in range(1, K + 1):
        # Within block (i,j), the next label has (t-r)(t-c) available slots.
        fresh = defaultdict(lambda: [0] * (2 * k + 1))
        for (rows, cols), f in placements.items():
            for i, r in enumerate(rows):
                row = rows[:i] + (r + 1,) + rows[i + 1 :]
                for j, c in enumerate(cols):
                    a = A[i][j]
                    if not a:
                        continue
                    col = cols[:j] + (c + 1,) + cols[j + 1 :]
                    g = fresh[row, col]
                    for deg, b in enumerate(f):
                        if not b:
                            continue
                        w = a * b
                        g[deg] += r * c * w
                        g[deg + 1] -= (r + c) * w
                        g[deg + 2] += w
        placements = fresh
        coeff = {
            k - d: F(sum(col), fac(k))
            for d, col in enumerate(zip(*placements.values()))
            if sum(col)
        }
        if not (all(0 <= j <= k - 2 for j in coeff)):
            raise AssertionError(k, coeff)
        ans.append(coeff)
    return ans


def general_check(A, K):
    """Extract all first corrections through degree K for a general centered array."""
    n = len(A[0])
    if not (not any(map(sum, A)) and not any(map(sum, zip(*A)))):
        raise AssertionError("coefficient invariant failed")
    raw = inflate_coeff(A, K)
    T = A + [[0] * n for _ in range(n - len(A))]
    Q = [[0] * n + r for r in T] + [r + [0] * n for r in transpose(T)]
    power = eye(2 * n)
    B = [None]
    G = [F(1)]
    traces = {}
    for k in range(1, K + 1):
        power = matmul(power, Q)
        B.append([[x * (-1) ** (k - 1) for x in row] for row in power])
        traces[k] = sum(power[i][i] for i in range(n))
        G.append(sum(traces[j] * G[k - j] for j in range(1, k + 1)) / k)
    R = []
    nonzero = [False] * 3
    for k in range(K + 1):
        d = sum(B[a][i][i] * B[k - a][i][i] for a in range(1, k) for i in range(2 * n))
        e = f = 0
        for a in range(1, k):
            for b in range(1, k - a):
                c = k - a - b
                for i, j in product(range(2 * n), repeat=2):
                    e += B[a][i][j] * B[b][i][j] * B[c][i][j]
                    f += B[a][i][i] * B[b][i][j] * B[c][j][j]
        nonzero = [x or bool(y) for x, y in zip(nonzero, (d, e, f))]
        R.append(-F(3, 4) * d + F(1, 3) * e + F(1, 2) * f)
        GR = sum(G[a] * R[k - a] for a in range(k + 1))
        if not (G[k] == raw[k].get(0, 0)):
            raise AssertionError(k, G[k], raw[k])
        if not (GR == raw[k].get(1, 0)):
            raise AssertionError(k, GR, raw[k])
    if not (all(nonzero)):
        raise AssertionError("coefficient invariant failed")


def degrees(h, total, least=3):
    if h == 0:
        if total == 0:
            yield ()
        return
    for d in range(least, total // h + 1):
        for rest in degrees(h - 1, total - d, d):
            yield (d,) + rest


def kernels(u, v, j, cutoff=None):
    """T=uv^t. Terms c*z^d/(1-gamma*z^2)^(p+1/2) of G*Rj.
    Count stubs by the number of cross pairs, independent of vertex labels.
    """
    if j == 0:
        return {(0, 0): F(1)}
    M = [[sum(x**d for x in side) for d in range(2 * j + 3)] for side in [u, v]]
    ans = defaultdict(F)
    for h in range(1, 2 * j + 1):
        p = h + j
        if cutoff is not None and p > cutoff:
            break
        for deg in degrees(h, 2 * p):
            den = prod(deg) * prod(fac(x) for x in Counter(deg).values())
            for sides in product(range(2), repeat=h):
                mass = prod(M[b][d] for d, b in zip(deg, sides))
                if not mass:
                    continue
                a = sum(d for d, b in zip(deg, sides) if b == 0)
                b = 2 * p - a
                matches = 0
                for c in range(a % 2, min(a, b) + 1, 2):
                    r, s = (a - c) // 2, (b - c) // 2
                    mult = fac(a) * fac(b) // (fac(c) * 2 ** (r + s) * fac(r) * fac(s))
                    matches += mult
                    w = F((-1) ** (h + r + s) * mult, den) * mass * M[1][2] ** r * M[0][2] ** s
                    ans[2 * p - c, p] += w
                if not (matches == fac(2 * p) // (2**p * fac(p))):
                    raise AssertionError("coefficient invariant failed")
    return {k: x for k, x in ans.items() if x}


def rank_check(u, v, K):
    """For rank one, sum all compressed paths up to degree K."""
    A = [[x * y for y in v] for x in u]
    raw = inflate_coeff(A, K)
    g = sum(x * x for x in u) * sum(y * y for y in v)
    for j in range(K - 1):
        # The smallest path degree is p=h+j, so terms with p>K have no effect.
        gp = kernels(u, v, j, cutoff=K)
        for k in range(K + 1):
            total = 0
            for (d, p), c in gp.items():
                if k < d or (k - d) % 2:
                    continue
                a = (k - d) // 2
                total += c * g**a * prod(F(2 * i + 2 * p + 1, 2 * i + 2) for i in range(a))
            if not (total == raw[k].get(j, 0)):
                raise AssertionError(k, j, total, raw[k])


class SeriesTests(unittest.TestCase):
    def test_general_padded(self):
        general_check([[2, -1, -3, 2], [1, 3, -1, -3], [-3, -2, 4, 1]], 9)

    def test_general_square(self):
        general_check([[1, 0, 3, -4], [2, -4, -1, 3], [-2, 5, 0, -3], [-1, -1, -2, 4]], 7)

    def test_every_excess_in_rank_one(self):
        rank_check([2, -1, -1], [1, 3, -2, -2], 9)


if __name__ == "__main__":
    unittest.main()
