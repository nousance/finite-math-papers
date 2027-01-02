"""Exhaustively test the affine records on all 65,535 nonempty four-cube subsets."""

from collections import Counter
from itertools import product

from cube_hosts import encode, residual_word
from principal_blocks import independent_rows


def affine_dimension(words):
    return len(independent_rows([(*word, 1) for word in words])) - 1


def check():
    points = list(product(range(2), repeat=4))
    counts = Counter()
    for mask in range(1, 1 << len(points)):
        words = [word for i, word in enumerate(points) if mask >> i & 1]
        d = affine_dimension(words)
        allowance = d - (len(words)-1).bit_length()
        host = encode(words)
        image = [residual_word(word, host.inputs, host.signs, host.stored) for word in words]
        # Containment follows because the stored words belong to the image
        # and have the same affine dimension, determined independently.
        assert all(row in image for row in host.basis_words)
        assert affine_dimension(host.basis_words) == len(host.basis_words)-1
        assert affine_dimension(image) == len(host.basis_words)-1
        assert len(host.inputs) == d
        assert d <= host.dimension <= d + allowance
        assert all(-1 <= v <= 2 for row in host.basis_words for v in row)
        counts[d, host.dimension] += 1
    print(sum(counts.values()), "subsets", sorted(counts.items()))


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run with assertions enabled")
    check()
