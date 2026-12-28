"""Compares Theorem D of the paper with the published lists of all two-level polytopes of dimension 3 to 8.

Usage: python3 -I compare_polytope_lists.py FOLDER LARGEST
The folder has the files 3.tar.xz, 4.tar.xz, ... up to the dimension LARGEST, which is at most 8, from the
table "List of slack matrices" on https://mmacchia90.bitbucket.io/data.html. They continue the enumeration of
Bohn et al. ([BF] in the paper). Each file has one line "g d f v bits" for each combinatorial type, where the
bits are the slack matrix with f facets as rows and v vertices as columns. The program checks the SHA-256 sum
of each file, the number of polytopes, that no matrix has a repeated row or column, that the maximal pairs
(v, f) are those of Theorem D, and that just one polytope has each of these pairs. It ends with an error if a
check fails. It does not check that the lists are complete.
"""

import sys
import tarfile
from collections import Counter
from hashlib import sha256
from pathlib import Path

LISTS = {  # dimension: (number of polytopes on that page, SHA-256 sum of the file)
    3: (5, "b99d94a24d6445a32a6f9f81b1691cd90d2ded4c7ecd302ab0c690ebaec3ae11"),
    4: (19, "c29855bf7bb7279072beece7a0ad11385161993e9764cdbdf8057bcedeef9c9b"),
    5: (106, "307504fc17deee9ac1e64c2e03d2bd33b28c45833ced70a8c34d31b995e2af70"),
    6: (1150, "a0141caa0897e87eb453055afb7372e4fa9503923baecbc917b1c8d7ac6669e1"),
    7: (27292, "e02b2007ca8289e61632c1d3e5962062f15ce60e4804582b3329367080824543"),
    8: (1378453, "8cda31a4bb13b76500844264e3d1a479715122626e8ba0ca5a4e4a40e9f11bd5"),
}


def maximal(pairs):
    return {p for p in pairs if not any(q != p and q[0] >= p[0] and q[1] >= p[1] for q in pairs)}


def maximal_pairs(m):
    """The set F_m of Theorem D."""
    pairs = {(1, 1)}
    for _ in range(m):
        pairs = maximal({(2 * a, b + 1) for a, b in pairs} | {(a + 1, 2 * b) for a, b in pairs})
    return pairs


def lines(file):
    """The lines of the only member of the archive, which is read without being stored."""
    with tarfile.open(file, "r|xz") as archive:
        for member in archive:
            assert member.isfile()
            yield from archive.extractfile(member)


def main():
    folder, largest = Path(sys.argv[1]), int(sys.argv[2])
    for d in range(3, largest + 1):
        number, digest = LISTS[d]
        file = folder / f"{d}.tar.xz"
        assert sha256(file.read_bytes()).hexdigest() == digest, f"{file} is not the file that was compared"
        found = Counter()
        for line in lines(file):
            mark, dimension, f, v, bits = line.split()
            f, v = int(f), int(v)
            assert mark == b"g" and int(dimension) == d and len(bits) == f * v and not bits.strip(b"01")
            rows = [bits[i * v:(i + 1) * v] for i in range(f)]
            assert len(set(rows)) == f and len(set(zip(*rows))) == v
            found[v, f] += 1
        assert found.total() == number
        expected = {(2 * a, 2 * b) for a, b in maximal_pairs(d - 1)}
        assert maximal(found) == expected, "Theorem D"
        assert all(found[p] == 1 for p in expected), "one polytope for each maximal pair"
        print(f"d={d}: {number} polytopes with {len(found)} different pairs (v, f). The {len(expected)} maximal pairs "
              "are those of Theorem D, and one polytope has each of them:")
        print("    " + ", ".join(f"({v}, {f})" for v, f in sorted(expected, reverse=True)), flush=True)


main()
