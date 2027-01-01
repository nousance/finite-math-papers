"""The effect of one missing value on an orbit, checked in integer arithmetic.

Use exponents modulo a to represent the a possible rotations. A mode has
weight 2, each present value of twice its modulus has weight 1. Work with
unnormalised probabilities. The omitted value sits at exponent zero.
"""
from collections import Counter
from itertools import combinations, product
from math import comb, fsum, log, log1p, prod


def anchored(d, j):
    """Words with prescribed j-letter support after the initial fixed letter."""
    return sum((-1)**t * comb(j-1, t) * (j-t)**d for t in range(j))


def sum_for(n, d, a, j, pairs):
    r = d+1
    return (a*2**r+a-j)**(n-r) * (a*2**comb(r+1, 2)+a-pairs)


def by_support(n, d, a):
    result = Counter()
    for j in range(1, min(d+1, a)+1):
        for tail in combinations(range(1, a), j-1):
            s = (0, *tail)
            pairs = {(x+y) % a for x in s for y in s}
            result[j] += anchored(d, j)*sum_for(n, d, a, j, len(pairs))
    return result


def direct(n, d, a):
    def count(word):
        return a*2**len(word) + sum(
            prod(int((x+y) % a != 0) for x in word) for y in range(a)
        )

    freq, masses = Counter(), Counter()
    for tail in product(range(a), repeat=d):
        labels = (0, *tail)
        j = len(set(labels))
        corner = tuple((x+y) % a for i, x in enumerate(labels) for y in labels[i:])
        masses[j] += count(labels)**(n-d-1)*count(corner)
        freq[j] += 1
    assert sum(freq.values()) == a**d
    for j in range(1, a+1):
        assert freq[j] == comb(a-1, j-1)*anchored(d, j)
    return masses


def log_ratio(K, d, a, j):
    """Evaluate the exact finite ratio after summing over supports of size j."""
    r = d+1
    t = comb(r+1, 2)

    def corner_sum(i):
        result = 0
        for tail in combinations(range(1, a), i-1):
            labels = (0, *tail)
            k = len({(x+y) % a for x in labels for y in labels})
            result += a*2**t+a-k
        return result

    return fsum((
        log(anchored(d, j+1)), -log(anchored(d, j)),
        K*log1p(-1/(a*2**r+a-j)),
        log(corner_sum(j+1)/corner_sum(j)),
    ))


def main():
    words = 0
    for a in range(2, 7):
        for d in range(1, 6):
            n = 2*d+5
            assert direct(n, d, a) == by_support(n, d, a)
            words += a**d
    print(f"Compared {words} words with the count by sets of rotations.")
    checked = 0
    for a in range(2, 9):
        for j in range(1, a):
            for z in (-2.0, 0.0, 1.5):
                d = 200
                K = round(a*2**(d+1)*(d*log1p(1/j) + log((a-j)/j) - z))
                value = log_ratio(K, d, a, j)
                assert abs(value-z) < 1e-9
                assert all(
                    (log_ratio(K, d, a, k) > 0) == (k < j)
                    for k in range(1, a) if k != j
                )
                checked += 1
    print(f"Checked {checked} numerical log odds at the changes, with all other comparisons.")
    a, d = 3, 200
    K = round(0.55*a*2**(d+1)*d)
    assert log_ratio(K, d, a, 1) > 20
    assert log_ratio(K, d, a, 2) < -20
    print("Two distinct rotations dominate for three modes, at y = 0.55.")


if __name__ == "__main__":
    main()
