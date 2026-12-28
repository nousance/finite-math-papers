"""Put together the sets T_0(n) and Gamma(n) for n <= 15, as in the proof of
Proposition B.6 of the paper on clique counts, and print the table of section 11.6.

The four files in the folder lists/ are outputs of exact_sets.cpp. A line
"n t k_1 k_2 ..." says that the numbers of antichains of orders on n points, or of
cliques of graphs on n vertices, from t on are exactly k_1, k_2, ...

The program checks every step of the proof that is not in the lists. It stops with
an error if a check fails. With the arguments

    orders=FILE graphs=FILE

it also reads outputs of exact_sets.cpp for theta = 0, which contain all orders or
all graphs, and compares them with the sets.
"""

import sys
from pathlib import Path

LISTS = Path(__file__).parent / "lists"


def read(name, numerator, exponent):
    """Return the sets in a file as {n: (t, set)}. Here t has to be the least
    integer that is at least 2^n times numerator / 2^exponent."""
    sets = {}
    for line in (LISTS / name).read_text().splitlines():
        n, t, *values = map(int, line.split())
        assert t == -(-numerator * 2**n // 2**exponent)
        assert values == sorted(set(values)) and values[0] >= t and values[-1] == 2**n
        sets[n] = t, set(values)
    return sets


def side_by_side_or_stacked(sets, n):
    """The numbers x y and x + y - 1 with x in sets[i], y in sets[n - i]."""
    return {
        z for i in range(1, n // 2 + 1) for x in sets[i] for y in sets[n - i] for z in (x * y, x + y - 1)
    }


def first_missing(values, start):
    while start in values:
        start += 1
    return start


def exact_sets():
    """Return the sets T_0(n) and Gamma(n) for 1 <= n <= 15."""
    orders, graphs = read("orders_14.txt", 1267, 14), read("graphs_14.txt", 1267, 14)
    assert orders == graphs and sorted(orders) == list(range(2, 15))

    # At most 14 points. Below t_n a point above all others is enough.
    T0 = {1: {2}}
    for n in range(2, 15):
        t, values = orders[n]
        assert T0[n - 1].issuperset(range(n, t - 1))
        T0[n] = set(range(n + 1, t)) | values
    Gamma = {n: set(T0[n]) for n in T0}

    # 15 points. The lines of these two files for n <= 14 are only a test.
    orders, graphs = read("orders_15.txt", 2791, 15), read("graphs_15.txt", 3500, 15)
    for n in range(2, 15):
        for t, values in orders[n], graphs[n]:
            assert values == {y for y in T0[n] if y >= t}
    t, values = orders[15]
    assert t == 2791 and side_by_side_or_stacked(T0, 15).issuperset(range(16, t))
    T0[15] = set(range(16, t)) | values
    t, values = graphs[15]
    assert t == 3500 and T0[15].issuperset(range(16, t))
    Gamma[15] = set(range(16, t)) | values
    return T0, Gamma


def main():
    T0, Gamma = exact_sets()
    T, f = {0: set()}, {}
    for n in range(1, 16):
        T[n] = T[n - 1] | T0[n]
        assert T[n] == T0[n] | set(range(2, n + 1))
        f[n] = first_missing(T[n], 2)
        assert f[n] == first_missing(Gamma[n], n + 1)
        # Three tests of the lists: sums and products of smaller sets, T_0 inside
        # Gamma, and the edge replacement for graphs.
        assert T0[n] >= side_by_side_or_stacked(T0, n) and T0[n] <= Gamma[n]
        assert n == 1 or Gamma[n - 1] - {n} <= Gamma[n]
    print("n      ", *(f"{n:5}" for n in T0))
    print("T_0(n) ", *(f"{len(T0[n]):5}" for n in T0))
    print("Gamma  ", *(f"{len(Gamma[n]):5}" for n in T0))
    print("f(n)   ", *(f"{f[n]:5}" for n in T0))
    for n in T0:
        if Gamma[n] != T0[n]:
            print(f"in Gamma({n}) and not in T_0({n}):", *sorted(Gamma[n] - T0[n]))
    print("T(n) is the union of T_0(n) and {2, ..., n} for all n <= 15")
    print("1383 in T(13):", 1383 in T[13], "  2 * 1383 in T_0(14):", 2 * 1383 in T0[14])
    for argument in sys.argv[1:]:
        kind, name = argument.split("=", 1)
        complete = read(Path.cwd() / name, 0, 0)
        for n, (_, values) in complete.items():
            assert values == {"orders": T0, "graphs": Gamma}[kind][n]
        print(f"the list of all {kind} on 2 to {max(complete)} points agrees")
    print("all checks passed")


if __name__ == "__main__":
    main()
