"""Compare the 94 coefficients with the supplied OEIS record by base."""
from pathlib import Path
import re
import sys

if not __debug__:
    raise SystemExit("Use Python with assertions enabled")
seq, counts = (Path(p).read_text() for p in sys.argv[1:])
expr, = re.findall(r"^%F A401077 2880\*a\(n\) = (.+?)\. - _Vladeta Jovovic_, Dec 06 2026", seq, re.M)
powers = {}
for t in expr.replace(" ", "").replace("-", "+-").split("+"):
    m = re.fullmatch(r"(-?\d+)(?:\*(\d+)\^n)?", t)
    assert m, t
    k = int(m[2] or 1)
    assert k not in powers
    powers[k] = int(m[1])
calc = dict(map(lambda x: map(int, x.split()), counts.split("b c\n")[-1].strip().splitlines()))
assert len(powers) == len(calc) == 94 and powers == calc
listed = [int(x) for row in re.findall(r"^%[STU] A401077 (.*)$",seq,re.M) for x in row.split(",") if x]
assert all(2880*z == sum(c*k**n for k,c in calc.items()) for n,z in enumerate(listed))
print("A401077, Vladeta Jovovic, December 6 2026. All 94 coefficients agree.")
print("Direct values agree through n =", len(listed)-1)
