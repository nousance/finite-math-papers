"""Numerical singular-value controls at the real and complex embeddings."""
from collections import Counter
from itertools import product

import mpmath as mp

if not __debug__:
    raise RuntimeError("Run with assertions enabled.")

mp.mp.dps = 384
tiny = mp.mpf("1e-45")
stats = Counter()


def join(a, b):
    assert a.rows == b.rows
    c = mp.zeros(a.rows, a.cols+b.cols)
    c[:, :a.cols] = a
    c[:, a.cols:] = b
    return c


def border(c, v, z):
    old = join(c,v)
    last = join(v.T,z)
    return join(old.T,last.T).T


def singular(a, r):
    # One independent diagonalisation to recover the left vectors.
    w, u = mp.eighe(a*a.H)
    assert all(x >= -tiny for x in w)
    indices = list(reversed(range(a.rows-r, a.rows)))
    assert w[indices[-1]] > mp.mpf("1e-280"), mp.nstr(w[indices[-1]],8)
    assert all(abs(w[i]) < mp.mpf("1e-330") for i in range(a.rows-r))
    return [mp.sqrt(w[i]) for i in indices], [u[:,i] for i in indices]


def reg(s, mu):
    return mp.fprod(mp.sqrt(x*x+mu*mu) for x in s)


def heights(s):
    return [max(mp.mpf(0),-mp.log(x)) for x in s]


def prefix(s,t):
    return sum(min(x,t) for x in heights(s))


def W(s,j):
    return sum(sorted(heights(s),reverse=True)[j:],mp.mpf(0))


def cost(s,h,depth,d):
    pts = sorted({mp.mpf(0),*heights(s),*heights(h)})
    ans = mp.mpf(0)
    for x,y in zip(pts,pts[1:]):
        z = (x+y)/2
        k = sum(v>z for v in heights(s))
        j = sum(v>z for v in heights(h))
        if k != j:
            assert k == j+1 or y-x <= tiny
            continue
        ans += 2*min(2*d,max(0,k-depth))*(y-x)
    return ans


def one_column(a, r, v):
    s, left = singular(a,r)
    h,_ = singular(join(a,v),r)
    scale = mp.sqrt(1+mp.norm(v)**2)
    for val,u in zip(s,left,strict=True):
        t = -mp.log(val)
        if t <= 0:
            continue
        drop = prefix(s,t)-prefix(h,t)
        assert -tiny <= drop <= t + tiny
        mag = abs((u.H*v)[0,0])
        assert mag <= 2*scale*mp.exp(drop-t) + tiny
        stats["projection bounds"] += 1
    for t in (*heights(s),*heights(h),mp.mpf(0)):
        mu = mp.exp(-t)
        q = reg(h,mu)/reg(s,mu)
        error = abs(mp.log(q/(reg(h,1)/reg(s,1))) - prefix(s,t)+prefix(h,t))
        assert error <= mp.log(2)+tiny
        stats["smoothing bounds"] += 1
    return h


def check(c,r,v,z,same):
    h = v.cols
    assert not same or h==1
    b = border(c,v,z)
    old = singular(c,r)[0]
    newer = singular(b,r if same else r+h)[0]
    seq = [old]
    a = c
    for j in range(h):
        v1 = v[:,j:j+1]
        seq.append(one_column(a,r,v1))
        a = join(a,v1)
    pts = sorted({mp.mpf(0),mp.mpf(172),*heights(newer),*(x for s in seq for x in heights(s))})
    X = seq[-1]
    correction = mp.log(reg(newer,1)/reg(old,1)) + (2*h+6)*mp.log(2)
    for t in pts:
        mu = mp.exp(-t)
        test = reg(newer,mu) * reg(old,mu) / reg(X,mu)**2
        target = 1 if same else mu**h
        assert test/target >= 1-tiny, (test,target)
        u = prefix(old,t)-prefix(X,t)
        if same:
            diff = prefix(X,t)-prefix(newer,t)-u
            assert diff >= -correction-tiny
            if diff < -mp.mpf("1e-6"):
                stats["nonzero comparison errors"] += 1
        else:
            assert prefix(newer,t) <= prefix(old,t)+h*t-2*u+correction+tiny
        stats["determinant inequalities"] += 1
    if same:
        energy = sum(W(old,j)-W(newer,j) for j in range(1,r+1))
        charge = sum(prefix(old,t)-prefix(X,t) for t in heights(old))
        lost = W(old,0)-W(newer,0)
        assert energy+2*lost+r*correction+tiny >= 2*charge
        stats["paired removals"] += 1
    else:
        for u,d in product((0,1,2,4),(1,2,6)):
            shifted = sum(W(old,j+h) for j in range(2+u,2+u+2*d))
            endpoint = sum(W(newer,j) for j in range(2+u,2+u+2*d))
            pay = sum(cost(k,j,u,d) for k,j in zip(seq,seq[1:]))
            assert endpoint <= shifted+pay+2*d*correction+tiny
            stats["tail shifts"] += 1
        stats[f"width {h}"] += 1


def fourier(m):
    return mp.matrix([[mp.expjpi(mp.mpf(2)*j*k/m)/mp.sqrt(m)
                       for k in range(m)] for j in range(m)])


def main():
    for depth in (2,10,38,93,146):
        vals = [3,mp.exp(-depth),mp.exp(-depth),mp.exp(-mp.mpf(depth)/3)]
        for m in (4,5):
            q = fourier(m)[:,:4]
            c = q*mp.diag(vals)*q.T
            for h in (0,mp.mpf("0.1"),mp.mpf(1),mp.mpc(2,-1)):
                # Bilinear cancellation permits large inverse images and a
                # bounded corner. At m=5 there is already a zero singular value.
                x = mp.matrix([1,h,h*mp.j,mp.sqrt(vals[-1])])
                z = mp.matrix([[mp.mpf(1)/3+1]])
                check(c,4,q*x,z,True)
            # An individual tiny singular value is removed in two separate parts.
            x = mp.matrix([0,mp.sqrt(vals[1]),0,0])
            check(c,4,q*x,mp.matrix([[1]]),True)
            if m==4:
                for h in (1,2):
                    v = q*mp.matrix([[mp.mpc((i+j)%2,i%3-1) for j in range(h)]
                                     for i in range(m)])
                    z = mp.eye(h)
                    check(c,4,v,z,False)
                    check(c,4,mp.zeros(4,h),mp.eye(h)*mp.exp(-depth/2),False)
    assert stats["nonzero comparison errors"]>0
    print(dict(stats))


if __name__ == "__main__":
    main()
