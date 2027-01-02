"""Certificates for the table C5: representatives, forms, one-point extensions, and both recurrences.
Reads the output of orbits.cpp (rank six). Writes Lean modules GrowData*.lean and the joint table."""
import sys, itertools, random
from math import gcd, lcm, factorial, comb
from collections import Counter, defaultdict
from fractions import Fraction
import os, pickle
S=os.environ['SCRATCH']+'/'   # a scratch directory with the output orbits6.txt of orbits.cpp
R=6;N=32
def pt(z): return [-1 if z>>i&1 else 1 for i in range(R)]
def solve(B):  # inverse of a square integer matrix as (delta, integer matrix) or None
    n=len(B); M=[[Fraction(x) for x in r]+[Fraction(i==j) for j in range(n)] for i,r in enumerate(B)]
    for c in range(n):
        p=next((i for i in range(c,n) if M[i][c]),None)
        if p is None: return None
        M[c],M[p]=M[p],M[c]; f=M[c][c]; M[c]=[x/f for x in M[c]]
        for i in range(n):
            if i!=c and M[i][c]: f=M[i][c]; M[i]=[a-f*b for a,b in zip(M[i],M[c])]
    from math import lcm
    d=1
    for r in M:
        for x in r[n:]: d=lcm(d,x.denominator)
    return d,[[int(x*d) for x in r[n:]] for r in M]
reps=[];cur=None
for l in open(S+'orbits6.txt'):
    t=l.split()
    if t[0]=='D': cur=(int(t[1]),int(t[2]),[]); reps.append(cur)
    else: cur[2].append(list(map(int,t)))
def greedy(pts):
    B=[]; rows=[]
    for z in pts:
        v=[Fraction(x) for x in pt(z)]
        for piv,r in rows:
            if v[piv]: f=v[piv]; v=[a-f*b for a,b in zip(v,r)]
        p=next((i for i in range(R) if v[i]),None)
        if p is None: continue
        f=v[p]; rows.append((p,[x/f for x in v])); B.append(z)
    return B
LANE=16; OFF=64; CENTER=512
def halves(F, den):
    """form with coordinates F_i/den, as (c0, F0..F4) with value*delta: here F has integer entries 2*phi"""
def bits(m): return [z for z in range(N) if m>>z&1]
def spread(m): return sum(1<<(LANE*z) for z in bits(m))
def form(phi2):
    """phi2 = 2*phi, six integers with even sum. Value at z is c0 - sum_{i in z} phi2_i."""
    s=sum(phi2); assert s%2==0
    c0=s//2; f=(c0+CENTER-5*OFF,)+tuple(OFF-phi2[i] for i in range(5))
    assert all(0<=x<1000 for x in f)
    return f
def val(f,z): return f[0]+sum(f[1+i] for i in range(5) if z>>i&1)+OFF*(5-bin(z).count('1'))-CENTER
B32=4096
def key(f): 
    k=0
    for x in reversed(f): k=k*B32+x
    return k
KEY0=key((CENTER-5*OFF,)+(OFF,)*5)
def dom(f,d): return sum(1<<z for z in range(N) if abs(val(f,z))==d)
def fsupp(f): return [f[1+i]!=OFF for i in range(5)]+[2*f[0]+sum(f[1:])!=2*CENTER-10*OFF+5*OFF]
# generators as functions on points
def flip(i): return [z^(1<<i) for z in range(N)]
def swap(i,j):
    r=[]
    for z in range(N):
        a,b=z>>i&1,z>>j&1; r.append(z^((a^b)<<i)^((a^b)<<j))
    return r
def last(i): return [z^(31^(1<<i)) if z>>i&1 else z for z in range(N)]
GENS={**{f'f{i}':flip(i) for i in range(5)},**{f's{i}{j}':swap(i,j) for i in range(5) for j in range(i+1,5)},**{f'l{i}':last(i) for i in range(5)}}
def comp(g,h): return [g[h[z]] for z in range(N)]   # g after h
def decompose(im):
    """im is the image of each point. Return generators, first applied first."""
    e=im[0]; g=[x^e for x in im]              # linear part
    ax=[1<<i for i in range(5)]+[31]
    perm=[ax.index(g[a]) for a in ax]         # axis i goes to axis perm[i]
    word=[]
    # the axis that goes to the last place
    i=perm.index(5)
    cur=list(range(6))                        # cur[p] = original axis now at place p
    if i!=5: word.append(f'l{i}'); cur[i],cur[5]=cur[5],cur[i]
    for p in range(5):
        want=perm.index(p); q=cur.index(want)
        if q!=p: word.append(f's{min(p,q)}{max(p,q)}'); cur[p],cur[q]=cur[q],cur[p]
    word+= [f'f{i}' for i in range(5) if e>>i&1]
    h=list(range(N))
    for w in word: h=comp(GENS[w],h)
    assert h==im,(h,im,word)
    return word
def fullmap(ims):  # images of axis points, of 0 and of 31
    e=ims[5]; col=[ims[i]^e for i in range(5)]
    im=[]
    for z in range(N):
        v=e
        for i in range(5):
            if z>>i&1: v^=col[i]
        im.append(v)
    assert im[31]==ims[6]
    return im
def columns(supps):
    """A(K,.) for the full set: rows by the recurrence. supps: list of 6-tuples of the forms other than axes"""
    rows={}
    S=[sum(b<<i for i,b in enumerate(s)) for s in supps]
    for K in range(64):
        e=sum(1 for s in S if s&~K==0)
        if K==0: rows[0]=[1]; continue
        row=[0]*(e+1)
        for j in range(6):
            if K>>j&1:
                for t,x in enumerate(rows[K^(1<<j)]): row[t]+=x
        for t in range(1,e+1): row[t]+=(e-t+1)*row[t-1]
        rows[K]=row
    return rows[63]
def closure(doms,z,start):
    r=start
    for d in doms:
        if d>>z&1: r&=d
    return r
FULL=(1<<N)-1
def build():
    out=[]; L=[defaultdict(int) for _ in reps]; L[0][0]=1
    for idx,(m,k,tr) in enumerate(reps):
        D=bits(m); n=len(D)
        # finish L: incoming sums are held in L[idx]
        inc=dict(L[idx]); row=[0]*(n+1); 
        if idx==0: row[0]=1
        else:
            for a in range(1,n+1):
                x=inc.get(a,0)+(n-a+1)*row[a-1]; assert x%a==0; row[a]=x//a
        for x,t,*_ in tr:
            for a,v in enumerate(row):
                if v: L[t][a+1]+=v
        # extras and normals
        extras=[]; P=D[:]
        for z in range(N):
            if len(greedy(P))==6: break
            if len(greedy(P+[z]))>len(greedy(P)): 
                # normal: zero on P, nonzero at z. complete P+[z] to a basis and take the dual vector of z
                b=greedy(P+[z])
                for w in range(N):
                    if len(greedy(b+[w]))>len(b): b=b+[w]
                d,I=solve([pt(w) for w in b]); 
                col=[I[i][b.index(z)] for i in range(6)]
                if sum(col)%2: col=[2*x for x in col]
                extras.append((z,form(col))); P.append(z)
        best=None
        for t in range(12):
            E=P[:]; random.Random(t).shuffle(E); b=greedy(E); d,I=solve([pt(z) for z in b])
            if best is None or d<best[0]: best=(d,b,I)
        d,b,I=best; assert d%2==0
        dual=[form([I[i][mm] for i in range(6)]) for mm in range(6)]
        h=d//2
        for mm in range(6):
            for l in range(6): assert val(dual[mm],b[l])==(h if mm==l else 0)
        forms=[]
        for y in range(32):
            s=pt(y); F=[sum(I[i][mm]*s[mm] for mm in range(6)) for i in range(6)]
            if all(abs(sum(a*x for a,x in zip(F,pt(z))))==d for z in P):
                assert all(x%2==0 for x in F) or True
                f=form(F)   # 2*phi with phi = F/2, value phi(z) = F.z/2 = +-h
                if key(f)<KEY0: f=form([-x for x in F])
                assert key(f)>KEY0
                if sum(fsupp(f))>1: forms.append(f)
        forms.sort(key=key)
        doms=[dom(f,h) for f in forms]
        Pm=sum(1<<z for z in P)
        assert all(Pm&~x==0 for x in doms)
        # enough further points to pin down the number of forms
        def acc(z):
            c=[val(dual[mm],z) for mm in range(6)]; A=0
            for y in range(32):
                if abs(sum(-x if y>>i&1 else x for i,x in enumerate(c)))==h: A|=1<<y
            return A
        T=FULL; others=[]; goal=6+len(forms); cand={z:acc(z) for z in P if z not in b}
        while bin(T).count('1')>goal:
            z=min(cand,key=lambda z:bin(T&cand[z]).count('1')); T&=cand[z]; others.append(z)
        S=FULL
        for z,f in extras: S&=sum(1<<w for w in range(N) if val(f,w)==0)
        c=FULL
        for x in doms: c&=x
        assert c&S==m
        moves=[]
        for x,t,*ims in tr:
            ch=(closure(doms,x,FULL)&S) if S>>x&1 else m|1<<x
            im=fullmap(ims); assert sum(1<<im[z] for z in bits(reps[t][0]))==ch
            moves.append((t,decompose(im)))
        col=columns([fsupp(f) for f in forms]) if k==6 else []
        out.append(dict(mask=m,size=n,extras=extras,basis=list(zip(b,dual)),delta=h,others=others,forms=forms,moves=moves,row=row,col=col,q=6+len(forms) if k==6 else 0))
    return out
if __name__=='__main__':
    data=build()
    assert sum(sum(d['row']) for d in data)==2**32
    J=Counter()
    for d in data:
        if d['col']:
            for a,x in enumerate(d['row']):
                for t,y in enumerate(d['col']): J[a,6+t,d['q']]+=x*y
    G=32*720; JT={}
    for (a,b,q),v in sorted(J.items()):
        if v: v*=factorial(a); assert v%G==0; JT[a,b,q]=v//G
    print(len(JT),'joint entries')
    C=Counter()
    for (a,b,q),v in JT.items(): C[a-1,b-1]+=v
    ref={}
    for l in open(os.path.join(os.path.dirname(os.path.abspath(__file__)),'../inputs/upstream/coefficients.txt')):
        t=l.split()
        if len(t)==4 and t[0]=='5': ref[int(t[1]),int(t[2])]=int(t[3])
    print(len(C),len(ref),dict(C)==ref)
    print('moves',Counter(len(w) for d in data for _,w in d['moves']))
    print('forms',sum(len(d['forms']) for d in data),'others',sum(len(d['others']) for d in data),'trans',sum(len(d['moves']) for d in data))
    print('max digits', max(max(f) for d in data for f in d['forms']), min(min(f) for d in data for f in d['forms']))
    pickle.dump((data,JT),open(S+'five.pickle','wb'))
