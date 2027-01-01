"""Check the extra moving tail on principal extensions, using integer arithmetic."""
from collections import Counter

from .layer_paths import corner, det, extra_matrices, layers, matrices

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")


def tail(heights, j):
    return sum(max(k-j, 0) for k in heights)


def interval(heights, u, d):
    return sum(tail(heights, j) for j in range(u+2, u+2*d+2))


def scaled(heights, u, d):
    """96 times the proposed potential before the prime weight."""
    return 99*interval(heights, u, d) + 12*u*tail(heights, u+2)


def check(path, dest, stats):
    """One prime. The intermediate column quotients come before the final rows."""
    h = len(path)-1
    assert h in (1, 2)
    assert all(len(row) == len(dest) for row in path)
    for d in (1, 2, 3, 5):
        for u in (0, 1, 2, 3, 8, 32*d, 32*d+1, 32*d+9):
            old = path[0]
            s = tail(old, u+h+2)
            total = price = discount = 0
            for before, after in zip(path[:-1], path[1:], strict=True):
                assert all(v-w in (0,1) for v,w in zip(before, after, strict=True))
                tall = [v for v,w in zip(before, after, strict=True) if v == w and v > u]
                b, q = len(tall), sum(tall)
                y = sum(min(2*d, k-u) for k in tall)
                assert y <= min(q-u*b, s+4*b, 2*d*b)
                z = 198*y + 24*u*b - 12*s
                total += z
                if u > 32*d:
                    assert z <= 64*q - 24*u*b
                    price += 64*q
                    discount += 24*u*b
                    stats["early nonempty"] += int(b > 0)
                elif u:
                    assert z <= 189*q - 96*u*b
                    price += 189*q
                    discount += 96*u*b
                    stats["near nonempty"] += int(b > 0)
                else:
                    # The final excess bound per prime is 3b/8. After summing
                    # with prime weights it is at most 3/8 per border column.
                    assert z <= 189*q + 36*b
                    price += 189*q + 36*b
                stats["charges"] += 1
            delta = scaled(dest,u,d) - scaled(old,u+h,d)
            assert delta <= total <= price - discount
            stats["steps"] += 1
            stats["increases"] += int(delta > 0)
            naive = 99*(interval(dest,u,d) - interval(old,u+h,d))
            if u and naive > price:
                stats["extra tail needed"] += 1


def actual(b, h, stats):
    m = len(b)-h
    rows = range(m)
    quots = [layers(corner(b, rows, range(m+i))) for i in range(h+1)]
    end = layers(b)
    for p in {p for p,_ in quots[0].keys() | end.keys()} | {2}:
        last = max((e for a,e in quots[0].keys() | end.keys() if a == p), default=0)
        seq = [(p,e) for e in range(1,last+1)]
        check([[v[pe] for pe in seq] for v in quots], [end[pe] for pe in seq], stats)
    stats["actual"] += 1


def main():
    stats = Counter()
    for stream in (matrices(4,(0,1)), matrices(3,(-1,0,1)), extra_matrices()):
        for b in stream:
            if det(b):
                for h in (1,2):
                    if det(corner(b, range(len(b)-h), range(len(b)-h))):
                        actual(b,h,stats)
    # A disjoint union of triangles has one layer at two. Attach the
    # absent vertex of one or two isolated edges to make new triangles.
    # All column classes vanish and the added rows increase height by h.
    for k in (6,24,40,66,88,102,190,300):
        for h in (1,2):
            check([[k] for _ in range(h+1)], [k+h], stats)
            stats["triangle borders"] += 1
    # Longer intervals make the deficit of a naive 33/32 multiplier visible.
    for k in (80,150,500):
        d, h, u = k, 1, 1
        old, new = [k], [k+1]
        s = tail(old, u+h+2)
        q, b, y = k, 1, k-u
        z = 198*y+24*u*b-12*s
        delta = scaled(new,u,d)-scaled(old,u+h,d)
        naive = 99*(interval(new,u,d)-interval(old,u+h,d))
        assert naive > 189*q and delta <= z <= 189*q-96*u*b
        stats["extra tail needed"] += 1
    assert min(stats[k] for k in ("increases", "early nonempty", "near nonempty",
                                  "extra tail needed")) > 0
    print(dict(stats))


if __name__ == "__main__":
    main()
