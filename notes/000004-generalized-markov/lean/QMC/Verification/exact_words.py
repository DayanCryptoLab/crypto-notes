"""Integer cross-check of both minima, reduced bases and the periodic witnesses."""
if not __debug__: raise RuntimeError("Do not run with assertions disabled")
from itertools import product
from fractions import Fraction
from math import gcd
def cont(w):
    p,q=0,1
    for c in reversed(w):
        p,q=q,c*q+p
    return p,q
def q(w): return cont(w)[1]
def gram(u,v): return sum(i*j for i,j in zip(u,v))
def reduce(N,g):
    u,v=(N,0),(-g,1)
    for _ in range(3000):
        A,B,C=gram(u,u),gram(u,v),gram(v,v)
        if A>C: u,v=v,u
        elif B<0: v=tuple(-i for i in v)
        elif 2*B>A: v=tuple(j-i for i,j in zip(u,v))
        else: return A,B,C
    raise ValueError('failed reduction')
def finite(w):
    g,N=cont(w)
    if N==1: return None
    assert gcd(g,N)==1
    candidates=[]
    for y in range(N+1):
        v=(g*y)%N
        x=min(v,N-v) if y else N
        candidates.append((x,y))
    L=min(x+y for x,y in candidates)
    R=min(x*x+y*y for x,y in candidates)
    ds=[(q(w[:i]),q(w[i+1:])) for i in range(len(w))]
    assert all(((g*x+(-1)**(i+1)*y)%N==0) for i,(x,y) in enumerate(ds))
    assert min(x+y for x,y in ds)==L
    assert min(x*x+y*y for x,y in ds)==R
    assert R<=L*L<=2*R
    assert (2*R==L*L)==any(x==y and x+y==L and x*x+y*y==R for x,y in candidates)
    A,B,C=reduce(N,g)
    assert A==R and A*C-B*B==N*N
    rho2=Fraction(C*(A+C-2*B),N*N)
    M=max(w)
    assert Fraction(4,3)<rho2<=1+Fraction((M+2)**2,4)
    assert 4*N<=(M+2)*L*L and 2*N<=(M+2)*R
    return (L*L==2*R),sum(1 for x,y in candidates if x+y==L)>1
def large(w):
    M=max(w)
    if M==1: return False
    k=6*len(w)+w.index(M)
    l=(w*7)[:k]
    x=q(l)
    assert x>M+1
    r=()
    while (M+1)*q(r)**2<x*x:
        r=r+(w[(k+1+len(r))%len(w)],)
    y=q(r)
    g,N=cont(l+(M,)+r)
    assert (g*x+(-1)**(k+1)*y)%N==0
    assert 8*(x*x+y*y)<=7*N and 8*(x+y)**2<=13*N
    return True
stats=[0]*5
for m in range(1,5):
    for w in product(range(1,6),repeat=m):
        stats[0]+=1
        a=finite(w)
        if a is not None:
            stats[1]+=1
            stats[2]+=a[0]
            stats[3]+=a[1]
        stats[4]+=large(w)
print('words, grids, upper equalities, abs-coordinate length ties, non-golden common witnesses =',stats)
