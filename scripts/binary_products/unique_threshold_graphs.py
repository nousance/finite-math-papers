"""Counts the threshold graphs whose pair is an element of F_m, for the remark at the end of Section 13.5.

Usage: python3 unique_threshold_graphs.py M
A threshold graph on m >= 2 vertices has an isolated or a universal vertex, but not both (Lemma 19), so it is
made from exactly one threshold graph on m-1 vertices, up to isomorphism. If its pair is an element of F_m, then
the pair of the smaller graph is an element of F_(m-1). So the program keeps, for each element of F_m, the words
of all threshold graphs that have this pair. The word of a graph has one letter for each vertex after the first:
I for an isolated vertex and U for a universal one. For m up to 16 the program compares the result with a list
of all 2^(m-1) threshold graphs. It prints the elements of F_m that belong to more than one graph, for all m up
to M. The arithmetic is exact. The program ends with an error if a check fails.
"""

import sys
from itertools import product

from binary_pairs import maximal_pairs


def step(pair, letter):
    a, b = pair
    return (a + 1, 2 * b) if letter == "I" else (2 * a, b + 1)


def all_graphs(m, front):
    """The words of all threshold graphs on m vertices with a pair in F_m, without the recursion."""
    found = {}
    for word in product("IU", repeat=m - 1):
        pair = (2, 2)
        for letter in word:
            pair = step(pair, letter)
        if pair in front:
            found.setdefault(pair, set()).add("".join(word))
    return found


def main():
    last, graphs, several = int(sys.argv[1]), {(2, 2): {""}}, False
    for m in range(1, last + 1):
        front = maximal_pairs(m)
        if m > 1:
            larger = {}
            for pair, words in graphs.items():
                for letter in "IU":
                    new = step(pair, letter)
                    if new in front:
                        larger.setdefault(new, set()).update(word + letter for word in words)
            graphs = larger
        assert set(graphs) == front, "each element occurs"
        assert m > 16 or graphs == all_graphs(m, front), "the recursion"
        for pair, words in sorted(graphs.items()):
            if len(words) > 1:
                several = True
                print(f"m={m}: the pair {pair} belongs to {len(words)} threshold graphs: {', '.join(sorted(words))}")
                if words == {word.translate(str.maketrans("IU", "UI")) for word in words}:
                    print(f"m={m}: the complement of each of these graphs is another one of them")
    print(f"For m from 1 to {last} every {'other ' if several else ''}element of F_m belongs to one threshold graph")


main()
