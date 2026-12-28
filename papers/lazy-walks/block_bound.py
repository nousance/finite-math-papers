"""A sharp comparison and a witnessing sign system, with nonuniform lazy rates.

For parameters p[0:n] and rank k the theorem says 2**k * M * cost <= Z.
The equal-rate path uses balanced block sizes. Otherwise the optimisation
is exponential, intended for small n. All arithmetic uses fractions.
"""

from dataclasses import dataclass
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from math import prod


@dataclass(frozen=True)
class Bound:
    cost: Fraction
    blocks: tuple[tuple[int, ...], ...]
    n: int
    k: int

    @property
    def fair_over_lazy(self):
        """The exact maximum of M/Z for this length, rank and probability list."""
        return Fraction(1, 2 ** self.k) / self.cost

    def witness(self):
        """Return integer rows and an affine target attaining the bound."""
        if self.n == self.k:
            return [[int(i == j) for j in range(self.n)] for i in range(self.n)], [1] * self.n
        rows = []
        for block in self.blocks:
            for i in block[1:]:
                row = [0] * self.n
                row[block[0]], row[i] = 1, -1
                rows.append(row)
        return rows, [0] * self.k


def optimum(probabilities, rank):
    """Return the minimum cost, one partition and the associated sharp bound."""
    p = tuple(map(Fraction, probabilities))
    n = len(p)
    if not isinstance(rank, int) or not 0 <= rank <= n:
        raise ValueError("rank must be an integer in [0, n]")
    if any(not 0 <= u <= Fraction(1, 32) for u in p):
        raise ValueError("each direction probability must lie in [0, 1/32]")
    q = tuple(1 - 2 * u for u in p)
    size = n - rank
    if not size:
        return Bound(prod(q, start=Fraction(1)), (), n, rank)
    if size == n:
        return Bound(Fraction(1), tuple((i,) for i in range(n)), n, rank)

    if len(set(p)) == 1:
        small, extra = divmod(n, size)
        step, stay = p[0], q[0]
        cost = (stay ** small + 2 * step ** small) ** (size - extra)
        cost *= (stay ** (small + 1) + 2 * step ** (small + 1)) ** extra
        offsets = [i * small + min(i, extra) for i in range(size + 1)]
        blocks = tuple(tuple(range(i, j)) for i, j in zip(offsets, offsets[1:]))
        return Bound(cost, blocks, n, rank)

    @lru_cache(maxsize=None)
    def price(block):
        return prod(q[i] for i in block) + 2 * prod(p[i] for i in block)

    @lru_cache(maxsize=None)
    def solve(slots, count):
        if count == 1:
            return price(slots), (slots,)
        if len(slots) == count:
            return Fraction(1), tuple((i,) for i in slots)
        best = None
        for n_more in range(len(slots) - count + 1):
            for more in combinations(slots[1:], n_more):
                first = (slots[0],) + more
                remaining = tuple(i for i in slots[1:] if i not in more)
                cost, rest = solve(remaining, count - 1)
                choice = price(first) * cost, (first,) + rest
                if best is None or choice < best:
                    best = choice
        return best

    cost, blocks = solve(tuple(range(n)), size)
    solve.cache_clear()
    price.cache_clear()
    return Bound(cost, blocks, n, rank)


if __name__ == "__main__":
    for rates, k in [
        ([Fraction(1, 32)] * 7, 5),
        ([Fraction(1, 32)] * 4, 2),
        ([Fraction(1, 32)] * 3 + [Fraction(1, 27002)], 2),
    ]:
        result = optimum(rates, k)
        print(f"n={result.n} k={k}  blocks={result.blocks}  M/Z={result.fair_over_lazy}")
