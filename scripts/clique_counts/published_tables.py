"""Compare the sets T_0(n) for 3 <= n <= 15 with the tables of A. Flammenkamp.

    python3 -I published_tables.py FOLDER

FOLDER holds the files T3.txt to T15.txt, which are linked from
https://wwwhomes.uni-bielefeld.de/achim/com_addi_topo.html. They are not kept here.
A line "T(n,k)= c" of the file for n points says that up to homeomorphism there are
c > 0 topologies with the property T_0 on n points and with k open sets. The numbers
k in this file have to be the elements of our set T_0(n), which comes from
exact_sets.py. The program stops with an error if they are not.
"""

import re
import sys
from pathlib import Path

sys.path.insert(0, str(Path(__file__).resolve().parent))
from exact_sets import exact_sets, first_missing


def published(folder, n):
    """Return {k: c} for the topologies on n points."""
    table = {}
    for line in (Path(folder) / f"T{n}.txt").read_text(encoding="latin-1").splitlines():
        if line.strip():
            found = re.fullmatch(r"\s*T\(\s*(\d+)\s*,\s*(\d+)\)\s*=\s*(\d+)\s*", line)
            points, k, c = map(int, found.groups())
            assert points == n and k not in table and c > 0
            table[k] = c
    return table


def main(folder):
    T0, _ = exact_sets()
    for n in range(3, 16):
        table = published(folder, n)
        assert set(table) == T0[n]
        print(f"n = {n:2}: the same {len(table):4} numbers, {sum(table.values())} topologies,",
              f"least missing number above n + 1: {first_missing(table, n + 1)}")
    print("all tables agree")


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit(__doc__)
    main(sys.argv[1])
