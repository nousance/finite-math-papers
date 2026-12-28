"""Exact probabilities that two given rows of a uniform table are equal, or complementary.

    python3 pairs.py

Tables have n rows and n columns, 0/1 entries and all line sums d. A recursion over the rows counts the
completions. Its state says how many columns still need 0, 1, 2, ... ones. All arithmetic is with integers. The program
prints the probabilities multiplied by binom(n, d), as in the table of the paper, and their predicted limits.
"""
from collections import Counter
from functools import cache
from math import comb, e


@cache
def completions(rows, need, d, equal_pairs=0):
    """Fixed margins, with the first 2*equal_pairs rows paired in order.

    Each pair repeats its first row. need groups columns by remaining weight.
    """
    if not 0 <= 2 * equal_pairs <= rows:
        raise ValueError("invalid number of equal pairs")
    copies = 2 if equal_pairs else 1
    if rows == 0:
        return int(all(k == 0 for k, _ in need))
    if any(k > rows or k < 0 for k, _ in need):
        return 0

    def choose(i, left, ways, new):
        if i == len(need):
            if left == 0:
                yield ways, new
            return
        k, c = need[i]
        low, high = (c if k > rows - copies else 0), (c if k >= copies else 0)
        for x in range(low, min(high, left) + 1):
            yield from choose(i + 1, left - x, ways * comb(c, x), new + [(k - copies, x), (k, c - x)])

    total = 0
    for ways, new in choose(0, d, 1, []):
        merged = Counter()
        for k, c in new:
            merged[k] += c
        total += ways * completions(
            rows - copies,
            tuple(sorted((k, c) for k, c in merged.items() if c)),
            d,
            max(0, equal_pairs - 1),
        )
    return total


def scaled(n, d):
    """The two probabilities, times binom(n, d). The second is None unless 2d = n."""
    b, every = comb(n, d), completions(n, ((d, n),), d)
    start = lambda *cells: tuple(sorted((k, c) for k, c in cells if c))
    equal = b * completions(n - 2, start((d - 2, d), (d, n - d)), d) if d >= 2 else 0
    other = b * completions(n - 2, ((d - 1, n),), d) if 2 * d == n else None
    return b * equal / every, None if other is None else b * other / every


if __name__ == "__main__":
    assert completions(4, ((2, 4),), 2) == 90 and completions(6, ((3, 6),), 3) == 297200
    assert completions(8, ((4, 8),), 4) == 116963796250
    print("density 1/2")
    for n in range(4, 17, 2):
        x, y = scaled(n, n // 2)
        print(f"n={n:2d}  equal {x:.4f}  complementary {y:.4f}  ratio {y / x:.4f}")
    print(f"limits equal {1 / e:.4f}  complementary {e:.4f}  ratio {e * e:.4f}")
    print("density 1/3")
    for n in range(6, 19, 3):
        print(f"n={n:2d}  equal {scaled(n, n // 3)[0]:.4f}")
    print(f"limit equal {1 / e:.4f}")
