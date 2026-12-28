"""Count binary points from a list of output sums, without construction data.

The first line is k. Each further line gives two zero-based indices i and j.
The plane is the graph of all these sums on k real inputs. The point on the graph is
binary precisely when all its entries are bits and no listed pair is all ones.
A repeated index in a pair forces its bit to zero.
"""


def count_section(k, pairs):
    if k < 0:
        raise ValueError("negative input dimension")
    blocked = [0] * k
    allowed = (1 << k) - 1
    for i, j in pairs:
        if not (0 <= i < k and 0 <= j < k):
            raise ValueError("coordinate out of range")
        if i == j:
            allowed &= ~(1 << i)
        else:
            blocked[i] |= 1 << j
            blocked[j] |= 1 << i

    # Choose a set of indices with no pair inside it. Order changes only
    # the run time. Visiting 0 last is convenient after edge replacements.
    free = 0
    for i in range(1, k + 1):
        v = i % k
        if allowed & (1 << v) and not blocked[v] & free:
            free |= 1 << v

    def visit(remaining, available):
        # No more ones outside the free set. Its allowed bits are arbitrary.
        result = 1 << available.bit_count()
        # Otherwise branch on the least further one outside that set.
        while remaining:
            bit = remaining & -remaining
            remaining ^= bit
            mask = ~blocked[bit.bit_length() - 1]
            result += visit(remaining & mask, available & mask)
        return result

    return visit(allowed ^ free, free)


if __name__ == "__main__":
    import sys

    dimension = int(next(sys.stdin))
    print(count_section(dimension, (map(int, line.split()) for line in sys.stdin)))
