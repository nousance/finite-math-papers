"""Sum over maximal signed systems from the separate large-type census."""

from collections import Counter
from math import factorial
from pathlib import Path
import sys


def main(source, reference):
    if not __debug__:
        raise RuntimeError("Assertions must be enabled")
    result = Counter()
    with source.open() as data:
        for line in data:
            m, q, symmetry, *terms = map(int, line.split())
            assert len(terms) == m+q-26 and symmetry > 0
            rows, cols = terms[:m-13], terms[m-13:]
            assert rows[-1] == cols[-1] == 1
            for a, g in enumerate(rows, 14):
                for b, n in enumerate(cols, 14):
                    if g:
                        v, rem = divmod(factorial(a)*factorial(b)*g*n, symmetry)
                        assert not rem
                        result[a, b, q] += v
    total = Counter()
    for (a, b, q), v in result.items():
        total[a, b] += v
    assert all(total[b, a] == v for (a, b), v in total.items())
    with reference.open() as rows:
        expected = {(a, b, q): v for a, b, q, v in (map(int, row.split()) for row in rows)
                    if min(a, b) >= 14}
    assert result == expected
    print(f"Large-system check: {len(total)} ordered counts and {len(result)} capacity cells agree")


if __name__ == "__main__":
    main(*map(Path, sys.argv[1:]))
