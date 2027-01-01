"""Independent exhaustive checks for the single-coordinate and block switchings.

Each matrix is encoded by its triangular digits. All elimination is exact.
The greedy basis of kernel coordinates is computed using ranks of column
restrictions, without constructing a kernel vector or a projection.
"""
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def rank(matrix, modulus):
    rows = [list(x) for x in matrix]
    done = 0
    for j in range(len(rows[0]) if rows else 0):
        pivot = next((i for i in range(done, len(rows)) if rows[i][j]), None)
        if pivot is None:
            continue
        rows[pivot], rows[done] = rows[done], rows[pivot]
        x = rows[done]
        for y in rows[done + 1:]:
            if not y[j]:
                continue
            c = y[j]
            for h in range(j, len(x)):
                value = y[h] * x[j] - c * x[h]
                y[h] = value % modulus if modulus else value
        done += 1
    return done


def coords(matrix, modulus, s, deleted):
    # The kernel vectors zero on the deleted coordinates form the kernel
    # of the remaining columns.
    columns = [row for i, row in enumerate(matrix) if i not in deleted]
    return len(deleted) - s + rank(columns, modulus)


def analyze(n, base, modulus, test_blocks):
    points = tuple(range(n))
    positions = tuple(combinations_with_replacement(points, 2))
    powers = {pos: base**j for j, pos in enumerate(positions)}
    size = base**len(positions)
    ranks = bytearray(size)
    first_drop = bytearray([n]) * size
    basis = bytearray(size)
    masses = [1] * size
    branch = bytearray(size)
    forward = {}
    backwards = set()
    # Unequal, position-dependent product weights. All unnormalised
    # masses have a common omitted denominator.
    weights = {
        (i, j): tuple(1 + (2 * i + j + d) % (base + 1) for d in range(base))
        for i, j in positions
    }

    def atom(pos):
        values = weights[pos]
        return Fraction(max(values), sum(values))

    p = max(atom((i, i)) for i in points)
    q = max(atom(pos) for pos in positions if pos[0] != pos[1])
    events = [0] * (n + 1)
    by_branch = [[0] * (n + 1) for _ in range(2)]
    block_totals = [0] * (n + 1)
    for code, digits in enumerate(product(range(base), repeat=len(positions))):
        matrix = [[0] * n for _ in points]
        for pos, digit in zip(positions, reversed(digits), strict=True):
            i, j = pos
            matrix[i][j] = matrix[j][i] = digit
            masses[code] *= weights[pos][digit]
        s = ranks[code] = rank(matrix, modulus)
        events[s] += masses[code]
        drops = []
        for i in points:
            minor = [row[:i] + row[i + 1:] for row in matrix[:i] + matrix[i + 1:]]
            drops.append(s - rank(minor, modulus))
            assert (drops[-1] == 0) == (coords(matrix, modulus, s, {i}) == 1)
        if 1 in drops:
            first_drop[code] = drops.index(1)
            branch[code] = 1
        by_branch[branch[code]][s] += masses[code]
        if s == n:
            continue
        if 1 not in drops:
            representatives = []
            for i, drop in enumerate(drops):
                if drop or any(coords(matrix, modulus, s, {i, j}) == 1 for j in representatives):
                    continue
                representatives.append(i)
                for d in range(base):
                    if d == matrix[i][i]:
                        continue
                    target = code + (d - matrix[i][i]) * powers[i, i]
                    assert target not in forward
                    forward[target] = (code, i)
            assert len(representatives) >= n - s
        if not test_blocks:
            continue
        indices = []
        for i in points:
            if coords(matrix, modulus, s, indices + [i]) > len(indices):
                indices.append(i)
                basis[code] |= 1 << i
        assert len(indices) == n - s
        candidates = 0
        for width in range(1, len(indices) + 1):
            for subset in combinations(indices, width):
                a = subset[0]
                coherent = all(
                    (matrix[i][j] ^ matrix[i][a] ^ matrix[j][a] ^ matrix[a][a]) == 0
                    for i, j in combinations_with_replacement(subset, 2)
                )
                if not coherent:
                    continue
                target = code + sum(
                    (1 - 2 * matrix[i][j]) * powers[i, j]
                    for i, j in combinations_with_replacement(subset, 2)
                )
                edge = (target, subset[-1])
                assert edge not in backwards
                backwards.add(edge)
                block_totals[s] += 1
                candidates += 1
                # Check the predicted basis by elimination on the new array.
                changed = [row.copy() for row in matrix]
                for i in subset:
                    for j in subset:
                        changed[i][j] ^= 1
                assert rank(changed, modulus) == s + 1
                predicted = indices.copy()
                predicted.remove(subset[-1])
                actual = []
                for i in points:
                    if coords(changed, modulus, s + 1, actual + [i]) > len(actual):
                        actual.append(i)
                assert predicted == actual
        assert 4 * candidates >= (n - s) * (n - s + 2)

    for target, (source, index) in forward.items():
        assert ranks[target] == ranks[source] + 1
        assert first_drop[target] == index
    for target, missing in backwards:
        assert not basis[target] & (1 << missing)
    for s in range(n):
        k = n - s
        assert by_branch[0][s] * k * (1 - p) <= events[s + 1] * p
        assert by_branch[1][s] * (1 - q**k) <= n * q**k * events[s + 1]
        assert block_totals[s] <= (s + 1) * ranks.count(s + 1)
    print(n, base, modulus or "Q", size, len(forward), len(backwards), list(map(ranks.count, range(n + 1))))


if __name__ == "__main__":
    print("order alphabet field matrices single-arrows block-arrows unweighted-rank-counts")
    for n in range(2, 6):
        analyze(n, 2, None, True)
    for n, base, field in [(4, 3, None), (4, 3, 3), (5, 2, 2)]:
        analyze(n, base, field, False)
