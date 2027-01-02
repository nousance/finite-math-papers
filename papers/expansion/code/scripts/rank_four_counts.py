"""Compare the counts of sign matrices of rank three and four in connections.typ
with the square counts of OEIS A401073 and A401074. Exact arithmetic; needs sympy."""
from math import comb, factorial
from functools import lru_cache
from fractions import Fraction as F
import sympy as sp, itertools
@lru_cache(None)
def S2(n,k):
    if n==k: return 1
    if k==0 or k>n: return 0
    return k*S2(n-1,k)+S2(n-1,k-1)
def W(a,t): return 2**(t-a)*S2(t,a) if t>=a else 0
@lru_cache(None)
def Q(d,n):               # d x n sign matrices of rank d
    return 2**(d*n)-sum(N(s,d,n) for s in range(1,d)) if n>=d else 0
@lru_cache(None)
def N(d,m,n):             # Prop 3b, + correction at rank 4
    R,C=W(d,m),W(d,n)
    v=R*Q(d,n)+C*Q(d,m)-R*C*Q(d,d)
    if d==4: v+=921600*(W(5,m)*W(5,n)+2*W(5,m)*W(6,n)+2*W(6,m)*W(5,n))
    return v
print('U',[Q(d,d) for d in range(1,5)], 'N_4(6,6)',N(4,6,6))
def oeis(m,n):
    N1=F(8**m-12*6**m+30*5**m-35*4**m+24*3**m-10*2**m+2,6);F1=4**n-3*3**n+3*2**n-1
    N2=F(6**m-5*5**m+10*4**m-10*3**m+5*2**m-1,8);F2=5**n-6*3**n+8*2**n-3
    N3=4*N2;F3=5**n-4**n-3*3**n+5*2**n-2
    N4=F(5*(5**m-4*4**m+6*3**m-4*2**m+1),8);F4=6**n-2*4**n-4*3**n+9*2**n-4
    N5=F(4**m-3*3**m+3*2**m-1,6);F5=8**n-6*4**n-3*3**n+17*2**n-9
    return N1*F1+N2*F2+N3*F3+N4*F4+N5*F5
ok=all(F(N(4,m+1,n+1),2**(m+n+1))==oeis(m,n) for m in range(3,15) for n in range(3,15))
print('rank 4 vs A401074 separated, 3<=m,n<=14:',ok)
song=lambda n:F(8*32**n+30*30**n-75*25**n-144*24**n+300*20**n+180*18**n-140*16**n-300*15**n+96*12**n+150*10**n-72*9**n-112*8**n+138*6**n-30*5**n-8*4**n-36*3**n+14*2**n+1,24)
print('Song expanded form = products on 0..40:',all(song(n)==oeis(n,n) for n in range(41)))
ok2=all(F(N(3,n+1,n+1),2**(2*n+1))==F((3**n-2**(n+1)+1)*(2*4**n-3*3**n+1),2) for n in range(2,40))
print('rank 3 vs A401073 square:',ok2)
# symbolic: write a^m as x_a ; W_d closed form
m,n=sp.symbols('m n',positive=True,integer=True)
x={a:sp.Symbol(f'x{a}') for a in range(1,17)}; y={a:sp.Symbol(f'y{a}') for a in range(1,17)}
def Wc(d,v): return sum(sp.Rational((-1)**(d-j)*comb(d,j),2**d*factorial(d))*v[2*j] for j in range(1,d+1))
def Qc(d,v):  # 2^(dn)-sum N_s(d,n), as linear form in v
    r=v[2**d]
    for s in range(1,d):
        r-=W(s,d)*Qc(s,v)+Wc(s,v)*Q(s,d)-W(s,d)*Wc(s,v)*Q(s,s)
    return sp.expand(r)
N4=Wc(4,x)*Qc(4,y)+Wc(4,y)*Qc(4,x)-Wc(4,x)*Wc(4,y)*Q(4,4)+921600*(Wc(5,x)*Wc(5,y)+2*Wc(5,x)*Wc(6,y)+2*Wc(6,x)*Wc(5,y))
N4=sp.expand(N4)
# (m,n)->(m+1,n+1), divide by 2^(m+n+1): x_a -> a*(a/2)^m /2^0 ; overall factor 1/2
X={a:sp.Symbol(f'X{a}') for a in range(1,9)}; Y={a:sp.Symbol(f'Y{a}') for a in range(1,9)}
sub={x[a]:a*X[a//2] for a in range(2,17,2)}|{y[a]:a*Y[a//2] for a in range(2,17,2)}
lhs=sp.expand(N4.xreplace(sub)/2)
L=lambda c,v: sum(sp.Rational(k)*v[b] for b,k in c.items())
P=[({8:1,6:-12,5:30,4:-35,3:24,2:-10,1:2},sp.Rational(1,6),{4:1,3:-3,2:3,1:-1}),
({6:1,5:-5,4:10,3:-10,2:5,1:-1},sp.Rational(1,8),{5:1,3:-6,2:8,1:-3}),
({6:1,5:-5,4:10,3:-10,2:5,1:-1},sp.Rational(1,2),{5:1,4:-1,3:-3,2:5,1:-2}),
({5:1,4:-4,3:6,2:-4,1:1},sp.Rational(5,8),{6:1,4:-2,3:-4,2:9,1:-4}),
({4:1,3:-3,2:3,1:-1},sp.Rational(1,6),{8:1,4:-6,3:-3,2:17,1:-9})]
rhs=sp.expand(sum(c*L(a,X)*L(b,Y) for a,c,b in P))
print('symbolic difference:',sp.expand(lhs-rhs), ' terms:',len(lhs.as_ordered_terms()))
# brute force bits rank 3
import numpy as np
def brute(m,n):
    c=0
    cols=[tuple((v>>i)&1 for i in range(m)) for v in range(2**m)]
    from collections import Counter
    for t in itertools.combinations_with_replacement(range(2**m),n):
        A=sp.Matrix(m,n,lambda i,j:0)
        r=rank([cols[v] for v in t])
        if r==3:
            k=factorial(n)
            for z in Counter(t).values(): k//=factorial(z)
            c+=k
    return c
def rank(rows):
    M=[list(map(F,r)) for r in rows]; r=0
    for c in range(len(M[0])):
        p=next((i for i in range(r,len(M)) if M[i][c]!=0),None)
        if p is None: continue
        M[r],M[p]=M[p],M[r]
        for i in range(r+1,len(M)):
            if M[i][c]!=0:
                f=M[i][c]/M[r][c]; M[i]=[a-f*b for a,b in zip(M[i],M[r])]
        r+=1
    return r
for a,b in [(3,3),(3,4),(3,5),(4,4),(4,5)]: print('brute',a,b,brute(a,b),oeis(a,b))
