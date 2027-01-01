"""Finite controls for restrictions, symmetric shifts and singular borders.

The matrices in the examples have Gaussian integer entries. Only small
integer operations are done on the complex values, with all components
below 10,000 in absolute value. Elimination uses ordinary integers on
the realification. Transposes in the form are never conjugate transposes.
"""
from collections import Counter

from .kernel_borders import symmetric
from .switching import rank


def bareiss(a):
    """Row elimination with division by the preceding nonzero minor."""
    b = [list(x) for x in a]
    height = 0
    divisor = 1
    for j in range(len(b[0]) if b else 0):
        i = next((i for i in range(height, len(b)) if b[i][j]), None)
        if i is None:
            continue
        b[i], b[height] = b[height], b[i]
        piv = b[height]
        for row in b[height+1:]:
            for k in range(j+1, len(row)):
                q, r = divmod(row[k]*piv[j]-row[j]*piv[k], divisor)
                assert r == 0
                row[k] = q
            row[j] = 0
        divisor = piv[j]
        height += 1
    return height


def complex_rank(a):
    re, im = [], []
    for row in a:
        x = [int(z.real) for z in row]
        y = [int(z.imag) for z in row]
        assert all(abs(u)+abs(v) < 10000 and u+1j*v == z
                   for u, v, z in zip(x, y, row, strict=True))
        re.append(x + [-v for v in y])
        im.append(y + x)
    if not any(any(z.imag for z in row) for row in a):
        b = [[int(z.real) for z in row] for row in a]
        answer = bareiss(b)
        if len(b) <= 5:
            assert answer == rank(b, None)
        return answer
    r = bareiss(re + im)
    assert r % 2 == 0
    return r // 2


def dot(x, y):
    return sum(a*b for a, b in zip(x, y, strict=True))


def unit(n, i):
    return [int(i == j) for j in range(n)]


def configurations(n, imaginary):
    # The first t rows of U are an identity block, so a basis of its
    # transpose kernel is explicit. Empty matrices are included.
    zero = [[] for _ in range(n)]
    one = [[1] for _ in range(n)]
    groups = [unit(2, j%2) for j in range(n)]
    yield zero, zero, []
    yield one, zero, []
    yield groups, groups, [[1, -1], [-1, 1]]
    yield zero, groups, [[1, 2], [2, 0]]
    yield one, [[j-1, j*j] for j in range(n)], [[2, -1], [-1, 0]]
    if imaginary:
        mixed = [[1], [1], *[[1j**j] for j in range(2, n)]]
        v = [[1, 1j], [1, 1j], *[[j, -1j] for j in range(2, n)]]
        yield mixed, v, [[1, 1j], [1j, 2]]


def compare(samples, u, v, r):
    n, t, s = len(u), len(u[0]), len(r)
    assert u[:t] == [unit(t, i) for i in range(t)]
    vectors = [[-z for z in u[i]] + unit(n-t, i-t) for i in range(t, n)]
    assert all(dot(x, y) == 0 for x in vectors for y in zip(*u, strict=True))
    shift = [[dot([dot(row, b) for row in r], a) for b in v] for a in v]
    prescribed = [
        *[list(col)+[0]*(t+2*s) for col in zip(*u, strict=True)],
        *[list(col)+[0]*(t+s)+unit(s, j) for j, col in enumerate(zip(*v, strict=True))],
        *[[0]*(n+t)+unit(s, j)+r[j] for j in range(s)],
    ]
    assert complex_rank(prescribed) == t+2*s
    corners = Counter()
    coincidences = Counter()
    data = [tuple(a+b) for a, b in zip(u, v, strict=True)]
    groups = [tuple(i for i in range(n) if data[i] == label)
              for label in sorted(set(data), key=repr)]
    examples = Counter()
    for a in samples:
        b = [[x+y for x, y in zip(row, z, strict=True)] for row, z in zip(a, shift, strict=True)]
        compressed = [[dot(x, [dot(row, y) for row in b]) for y in vectors] for x in vectors]
        dim = n-t-complex_rank(compressed)
        full = [row+u[i]+v[i]+[0]*s for i, row in enumerate(a)] + prescribed
        assert dim == len(full)-complex_rank(full)
        examples["forms"] += 1
        examples["positive_loss"] += int(dim > 0)
        for group in groups:
            for k in range(2, len(group)+1):
                positions = group[:k]
                corners[positions] += 1
                if all(a[i] == a[positions[0]] for i in positions):
                    assert dim >= k-1
                    coincidences[positions] += 1
                    examples["duplicates"] += 1
    for positions, count in corners.items():
        k = len(positions)
        assert count == len(samples)
        assert coincidences[positions] == len({a[0][1] for a in samples})**(
            (n-k)*(n-k-1)//2 + n-k
        )
        examples["event_counts"] += 1
    return examples


def digits_case(a, x, y, d, base):
    """Substitute Xv,Yv, then compare with the separately imposed assignments."""
    n, h, p = len(a), len(x), len(x[0])
    assert bareiss(x) == p
    assert bareiss(d) == h
    # R=I, D has identity first h columns. Double the quadratic form.
    direct = [[0]*(n+p+h) for _ in range(n+p+h)]
    for i in range(n):
        direct[i][:n] = [2*z for z in a[i]]
    for j, col in enumerate(zip(*x, strict=True)):
        for k, other in enumerate(zip(*y, strict=True)):
            direct[n+j][n+k] = 2*dot(col, other)
    for j in range(h):
        for i, z in enumerate(d[j]+[-v for v in x[j]]):
            direct[n+p+j][i] = direct[i][n+p+j] = 2*z
    assert direct == list(map(list, zip(*direct, strict=True)))

    out = [[0]*(n+p+h) for _ in range(n+p+h)]
    for i in range(n):
        out[i][:n] = direct[i][:n]
        for j in range(h):
            out[i][n+p+j] = out[n+p+j][i] = 2*d[j][i]

    def assign(combo):
        k = len(out)
        for row in out:
            row.extend([0, 0])
        out.extend([[0]*(k+2), [0]*(k+2)])
        out[k][k+1] = out[k+1][k] = 1
        for i, z in combo.items():
            out[i][k+1] = out[k+1][i] = -z
        return k

    power = []
    for i, col in enumerate(zip(*(x+y), strict=True)):
        slots = [n+i]
        limit = max(map(abs, col))
        while limit >= base:
            slots.append(assign({slots[-1]: base}))
            limit //= base
        power.append(slots)

    def compute(row):
        coeff = {}
        for slots, value in zip(power, row, strict=True):
            z = abs(value)
            for i in slots:
                z, digit = divmod(z, base)
                coeff[i] = -digit if value < 0 else digit
            assert z == 0
        return assign(coeff)

    for j, (row, other) in enumerate(zip(x, y, strict=True)):
        left = compute(row)
        right = compute(other)
        out[left][right] = out[right][left] = 1
        out[n+p+j][left] = out[left][n+p+j] = -2
    assert max(abs(z) for row in out for z in row) <= base
    assert bareiss(out[n:]) == len(out)-n
    assert (len(out)-bareiss(out)) == (len(direct)-bareiss(direct))
    return len(out)


def assignment_sizes():
    count = 0
    maximum = 0
    d = [[1, 0, 1], [0, 1, -1]]
    for t in (-1023, -100, -3, 1, 5, 1000):
        x = [[t, 0], [t+3, 1]]
        # Y is a symmetric matrix times X. Thus X^T Y is symmetric.
        y = [x[1], [u+2*v for u, v in zip(*x, strict=True)]]
        for p in (1, 2):
            for a in symmetric(3, (0, 1)):
                order = digits_case(a, [z[:p] for z in x], [z[:p] for z in y], d, 4)
                maximum = max(maximum, order)
                count += 1
    print("Digit assignments", count, "largest order", maximum)


def main():
    assignment_sizes()
    total = Counter()
    for n, letters in ((4, (0, 1, -1)), (4, (0, 1, 1j)), (5, (0, 1))):
        samples = list(symmetric(n, letters))
        for u, v, r in configurations(n, 1j in letters):
            total += compare(samples, u, v, r)
    assert 0 < total["positive_loss"] < total["forms"]
    assert min(total["duplicates"], total["event_counts"]) > 0
    print("Bilinear restrictions", dict(total))


if __name__ == "__main__":
    main()
