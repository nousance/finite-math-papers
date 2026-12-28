"""The two examples of four types in Section 6.1 of the paper. Exact, standard library only.
Run: python3 -B four_types.py > four_types.txt

For x = e_2 and z = e_3 there is one curve a + b x + c z + d x^2 + e x z = 0 through the four types. Its pole is
x0 = -c/e. The program checks that the curve is irreducible. If types lie on both sides of x0, the size is 12. If x0 > 1/3 >= x for all types, it is 10."""
from fractions import Fraction as F

def coordinates(t):
    p = [F(a, sum(t)) for a in t]
    return p[0]*p[1] + p[0]*p[2] + p[1]*p[2], p[0]*p[1]*p[2]

def curve(types):
    rows = [[F(1), x, z, x*x, x*z] for x, z in map(coordinates, types)]
    for c in range(4):                                  # solve for a, b, c, d with e = 1
        p = next(i for i in range(c, 4) if rows[i][c]); rows[c], rows[p] = rows[p], rows[c]
        rows[c] = [v / rows[c][c] for v in rows[c]]
        for i in range(4):
            if i != c: rows[i] = [v - rows[i][c]*w for v, w in zip(rows[i], rows[c])]
    g = [-r[4] for r in rows] + [F(1)]
    assert all(g[0] + g[1]*x + g[2]*z + g[3]*x*x + g[4]*x*z == 0 for x, z in map(coordinates, types))
    return g

for types in ([(4, 16, 40), (7, 13, 40), (5, 26, 29), (4, 6, 50)], [(4, 12, 44), (13, 18, 29), (6, 7, 47), (4, 20, 36)]):
    g = curve(types); x0 = -g[2]; xs = sorted(coordinates(t)[0] for t in types)
    # the curve is irreducible: no type lies on the line x = x0, and the four points do not lie on one line
    (x1, z1), (x2, z2), *rest = map(coordinates, types)
    assert x0 not in xs and any((x2-x1)*(z-z1) != (x-x1)*(z2-z1) for x, z in rest)
    print(f"types {types} / 60\n  pole x0 = {x0} = {float(x0):.5f}, x of the types: {[f'{float(x):.5f}' for x in xs]}")
    if xs[0] < x0 < xs[-1]: print("  types on both sides of the pole: size 12")
    elif x0 > F(1, 3): print("  the pole lies beyond 1/3, so the whole curve of types lies on one side: size 10")
    else: raise SystemExit("not decided")
