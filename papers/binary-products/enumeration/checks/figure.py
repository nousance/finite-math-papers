"""Draw the actual finite conditional probabilities for the companion article."""
from collections import defaultdict
from fractions import Fraction
from pathlib import Path
import sys


HERE = Path(__file__).resolve().parent
LAST = 130
GAPS = (0, 2)
TEAL = "#0a625d"
RUST = "#b44e1e"
INK = "#182b38"


def curves():
    coefficients = defaultdict(dict)
    for source in (HERE.parent/"inputs"/"upstream"/"coefficients.txt", HERE/"next_coefficients.txt"):
        for line in source.read_text().splitlines():
            d, i, j, count = map(int, line.split())
            if d in (5, 6) and min(i, j) > d:
                coefficients[d+1][i+1, j+1] = count
    s = [[1] + [0]*64]
    for _ in range(LAST+max(GAPS)):
        t = s[-1]
        s.append([0]+[k*t[k]+t[k-1] for k in range(1, 65)])
    for r, lower, upper in ((6, 62, 93), (7, 36, 72)):
        prob = {}
        for g in GAPS:
            values = []
            for m in range(r+1, LAST+1):
                u, v = 0, 0
                for (a, b), c in coefficients[r].items():
                    value = c*s[m][a]*s[m+g][b]
                    if min(a, b) == r+1:
                        u += value
                    else:
                        v += value
                assert u+v > 0 and u != v
                values.append((m, Fraction(u, u+v)))
            prob[g] = values
        assert [m for m,y in prob[2*(r-6)] if 2*y > 1] == [*range(r+1,11), *range(lower,upper+1)]
        if r == 7:
            assert [m for m,y in prob[0] if 2*y > 1] == [8, 9, 10]
        yield r, prob


def label(x, y, text, *, color=INK, anchor="middle", size=12, bold=False):
    return (f'<text x="{x:.2f}" y="{y:.2f}" text-anchor="{anchor}" '
            f'font-family="Liberation Sans" font-weight="{700 if bold else 400}" '
            f'font-size="{size}" fill="{color}">{text}</text>')


def chart():
    yield '<svg xmlns="http://www.w3.org/2000/svg" width="600" height="251" viewBox="0 0 600 251">'
    yield '<rect width="600" height="251" fill="#f6f9fa"/>'
    for r, series in curves():
        start = 40+291*(r-6)
        end = start+242

        def x(m):
            return start+242*m/LAST

        def y(p):
            return float(182-144*p)

        yield label(start, 23, f"Real rank {r}", anchor="start", size=14, bold=True)
        yield label(end, 23, f"Smaller count = {r+1}", anchor="end", color=TEAL)
        for p, text in ((1, "1"), (Fraction(1, 2), "½"), (0, "0")):
            shade = "#849ba5" if text == "½" else "#ccd9df"
            yield f'<path d="M{start} {y(p):.2f}H{end}" stroke="{shade}"/>'
            yield label(start-8, y(p)+4, text, anchor="end")
        for m in (0, 25, 50, 75, 100, 125):
            yield f'<path d="M{x(m):.2f} 182v4" stroke="#849ba5"/>'
            yield label(x(m), 201, str(m))
        for gap, color in ((2, RUST), (0, TEAL)):
            points = " ".join(f"{x(m):.2f},{y(p):.2f}" for m,p in series[gap])
            dash = ' stroke-dasharray="5 3"' if gap else ""
            yield (f'<polyline stroke="{color}" stroke-width="2.15" fill="none"'
                   f' stroke-linejoin="round"{dash} points="{points}"/>')
    yield f'<path d="M40 228h28" stroke="{TEAL}" stroke-width="2.15"/>'
    yield label(75, 232, "Square", anchor="start")
    yield f'<path d="M154 228h28" stroke="{RUST}" stroke-width="2.15" stroke-dasharray="5 3"/>'
    yield label(189, 232, "Two extra columns", anchor="start")
    yield label(573, 232, "Horizontal axis     Shorter dimension", anchor="end")
    yield '</svg>'


if __name__ == "__main__":
    if not __debug__ or len(sys.argv) != 2:
        raise SystemExit("Supply a destination SVG with assertions enabled")
    Path(sys.argv[1]).write_text("\n".join(chart())+"\n", encoding="utf-8")
