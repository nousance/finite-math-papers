"""Compare the test runs of order_search.cpp and order_search_second.cpp with the
exact sets, as at the end of section B.4 of the paper on clique counts.

Both programs print the file lists/scan_13.txt when they are run with the arguments
-scan 13 1025 8191. A line "k v" says that 2^i k is in T(13 + i) exactly if
13 + i >= v, or for no i >= 0 if v = -1. The sets T(13), T(14) and T(15) come from
exact_sets.py. The program stops with an error if a comparison fails.

    order_search_test.py FILE

also reads an output of exact_sets.cpp for orders with theta <= 3821 / 2^15. It
compares the scan with the numbers in FILE, and it checks that 2^(n - 15) 3821 and
2^(n - 16) 8983 are not in T(n) for the numbers n in FILE.
"""

import sys
from pathlib import Path

from exact_sets import exact_sets


def main():
    T0, _ = exact_sets()
    T = {n: T0[n] | set(range(2, n + 1)) for n in T0}
    lines = (Path(__file__).parent / "lists" / "scan_13.txt").read_text().splitlines()
    scan = dict(tuple(map(int, line.split())) for line in lines)
    assert list(scan) == list(range(1025, 8192, 2))
    for k, v in scan.items():
        for i in range(3):
            assert (0 <= v <= 13 + i) == (2**i * k in T[13 + i])
    print(len(scan), "odd numbers k from 1025 to 8191")
    print("in T(13):", sum(0 <= v <= 13 for v in scan.values()))
    print("not in T(13), but 2^i k in T(13 + i) for some i:", {k: v for k, v in scan.items() if v > 13})
    print("no system:", sum(v < 0 for v in scan.values()))
    print("the scan agrees with T(13), T(14) and T(15)")
    for name in sys.argv[1:]:
        # From t on, T(n) is the union of the lists up to n.
        T = set()
        for line in Path(name).read_text().splitlines():
            n, t, *values = map(int, line.split())
            assert t * 2**15 < 3821 * 2**n + 2**15
            T.update(values)
            if n >= 13:
                assert all((0 <= v <= n) == (2 ** (n - 13) * k in T) for k, v in scan.items())
            for k, n0 in (3821, 15), (8983, 16):
                assert n < n0 or 2 ** (n - n0) * k not in T
        print(f"{name}: agrees with the scan for 13 <= n <= {n}")
        print(f"2^(n - 15) 3821 is not in T(n) for 15 <= n <= {n}")
        print(f"2^(n - 16) 8983 is not in T(n) for 16 <= n <= {n}")


if __name__ == "__main__":
    main()
