"""Independent review checks. Run with Python 3.9+ and NumPy.
The integral checks use integer counts on cells, not pairwise kernel identities.
All equalities are evaluated exactly. The sample sizes below are fixed to keep
all NumPy partial sums within signed 64-bit range. The path tests use Python ints.
"""
import math
from fractions import Fraction as F
from itertools import product
import numpy as np
if not __debug__:
    raise RuntimeError("Enable assertions to run this check.")

def cf(n,g):
    a=[]
    while g:
        d,r=divmod(n,g)
        a.append(d)
        n,g=g,r
    return a

def scaled_dedekind(n,g):
    # D(n,g) = 12 n s(g,n). Reciprocity allows huge moduli.
    pairs=[]
    while g:
        pairs.append((n,g))
        n,g=g,n%g
    assert n==1
    z=0
    for n,g in reversed(pairs):
        z,rem=divmod(n*n+g*g+1-3*n*g-n*z,g)
        assert rem==0
    return z

def cells(count,n,m,area):
    # Counts are constant in each open grid cell. Conditional mean of uv
    # is area/(4*n*n), and unconditional mean of u^2*v^2 is 1/9.
    c=count.cumsum(axis=0).cumsum(axis=1)
    e=F(int(c.sum()),n*n)-F(m,4)
    v=F(int((c*c).sum()),n*n)-F(m*int((c*area).sum()),2*n**4)+F(m*m,9)
    return e,v

def wrapped(n,g):
    # For an arc containing d grid sites starting at i, its endpoint cells
    # have weight 2/(2n^2) when 1<=d<n and mean length 3d/(3n).
    # Equal endpoint cells give a short empty or a long full arc, each
    # of weight 1/(2n^2). The full arc has mean length (3n-1)/(3n).
    # The empty case contributes zero to C^2 and C*area.
    # By simultaneous translation on the lattice, the x start can be fixed
    # at 0, leaving n equally weighted starts for the y arc.
    d=np.arange(1,n+1,dtype=np.int64)
    w=np.full(n,2,dtype=np.int64)
    w[-1]=1
    lengths=3*d
    lengths[-1]-=1
    points=(np.arange(n)*g)%n
    ystart=np.arange(n)
    mask=((points[None,:,None]-ystart[:,None,None])%n < d[None,None,:])
    c=mask.cumsum(axis=1,dtype=np.int64)
    wt=w[:,None]*w[None,:]
    area=lengths[:,None]*lengths[None,:]
    return F(int((wt*c*c).sum()),4*n**3)-F(int((wt*c*area).sum()),18*n**4)+F(n*n,9)

def grid_review():
    total=even=per=0
    for n in range(2,257):
        idx=np.arange(n,dtype=np.int64)
        a=2*idx+1
        area=a[:,None]*a[None,:]
        b=6*idx*(idx-n)+n*n
        for g in range(1,n):
            if math.gcd(n,g)!=1:
                continue
            r=(g*idx)%n
            s=F(int(((2*idx[1:]-n)*(2*r[1:]-n)).sum()),4*n*n)
            assert 12*n*s==scaled_dedekind(n,g)
            V=F(int((b*b[r]).sum()),36*n**3)+F(1,9)
            c=np.zeros((n,n),dtype=np.int64)
            c[idx,r]=1
            e,u=cells(c,n,n,area)
            assert e==s+F(3,4)
            assert u==3*V/4+e**2-F(5,72)+F(1,72*n*n)
            c[idx,(-r)%n]+=1
            assert int(c.sum())==2*n and int((c==2).sum())==math.gcd(2,n)
            f,v=cells(c,n,2*n,area)
            assert f==F(3,2)
            assert v==V/2+F(29,12)-F(1,24*n*n)+F(n%2==0,8*n*n)
            if n<=48:
                assert V==wrapped(n,g),(n,g)
                per+=1
            digits=cf(n,g)
            assert (len(digits)%2==1)==(2*pow(g,-1,n)<=n)
            assert abs(12*s+sum((-1)**(i+1)*d for i,d in enumerate(digits)))<=4
            total+=1
            even+=n%2==0
    print('PASS cell integrals, first moments, parity, reciprocity and reflection:',total,
          'reduced grids, 2 <= N <= 256, including',even,'even moduli (counting generators).')
    print('PASS four-endpoint integration of wrapped rectangles:',per,
          'reduced grids, 2 <= N <= 48.')

def paths():
    count=total=largest=0
    for k in (*range(3,21),25,50,100):
        pending=[(1,1,1,0,0,0,'')]
        while pending:
            x,y,n,A,B,H,w=pending.pop()
            if len(w)<10:
                pending.append((y,n,k*y*n-x,-B,-H,1-A,w+'L'))
                pending.append((x,n,k*x*n-y,-A,-H,1-B,w+'R'))
            if not w:
                continue
            t=len(w)
            assert 0<x<=y<n and n>=(k-1)**t
            assert x*x+y*y+n*n+k==k*x*y*n+3
            g=(x*pow(y,-1,n))%n
            assert math.gcd(g,n)==math.gcd(x,y)==1
            d=scaled_dedekind(n,g)
            assert abs(d-2*(k-3)*H*n)*(k-2)<=k*(k-3)*(n-1)
            digits=cf(n,g)
            assert max(digits)<=k-1
            alt=sum((-1)**(i+1)*c for i,c in enumerate(digits))
            assert abs(d+alt*n)<=4*n
            assert (abs(alt+2*(k-3)*H)-4)*n*(k-2)<=k*(k-3)*(n-1)
            if w=='L'*t:
                assert H==int(1<=t%6<=3)
                if k>=4:
                    assert (len(digits)%2==1)==(t%6<=2)
            if w=='R'*t:
                assert H==(t+1)//2 and digits==[k-2,1]*(t-1)+[k-1]
            count+=1
            largest=max(largest,n.bit_length())
        # Enumerate all solutions independently by solving the quadratic
        # in N. From k*x*y*N = x^2+y^2+N^2+k-3 <= 3*N^2+k-3,
        # x*y <= (3*B+k-3)/k whenever N<=B.
        bound=10000
        product_bound=(3*bound+k-3)//k
        found=set()
        for x in range(1,math.isqrt(product_bound)+1):
            for y in range(x,product_bound//x+1):
                disc=(k*x*y)**2-4*(x*x+y*y+k-3)
                if disc<0:
                    continue
                s=math.isqrt(disc)
                if s*s!=disc:
                    continue
                for b in {k*x*y+s,k*x*y-s}:
                    if b%2==0 and y<b//2<=bound:
                        found.add((x,y,b//2))
        pending=[(1,1,1)]
        tree=set()
        while pending:
            x,y,n=pending.pop()
            for p in ((y,n,k*y*n-x),(x,n,k*x*n-y)):
                if p[2]<=bound and p not in tree:
                    pending.append(p)
                    tree.add(p)
        assert found==tree
        total+=len(tree)
    print('PASS signed drift, digits and both branches:',count,
          'labeled paths, depth 1..10, k in {3..20,25,50,100}. Largest modulus in bits:',largest)
    print('PASS independent solution enumeration and tree agree:',total,
          'nonroot (k,x,y,N) with N <= 10000 over these parameters.')

def finite_minima():
    # Every residue y is considered for each denominator at most 256.
    def pq(w):
        p,q=0,1
        for d in reversed(w):
            p,q=q,d*q+p
        return p,q
    grids=words=0
    for n in range(2,257):
        for g in range(1,n):
            if math.gcd(n,g)!=1:
                continue
            candidate=[(n,0)]
            for y in range(1,n+1):
                x=(g*y)%n
                candidate.append((min(x,n-x),y))
            ml=min(x+y for x,y in candidate)
            r=min(x*x+y*y for x,y in candidate)
            assert (ml*ml==2*r)==any(x==y and x*x+y*y==r and x+y==ml for x,y in candidate)
            w=cf(n,g)
            for v in (w,w[:-1]+[w[-1]-1,1]):
                assert (g,n)==pq(v)
                rev,q=pq(v[::-1])
                assert q==n and (g*rev+(-1)**len(v))%n==0
                choices=[(pq(v[:i])[1],pq(v[i+1:])[1]) for i in range(len(v))]
                assert ml==min(x+y for x,y in choices)
                assert r==min(x*x+y*y for x,y in choices)
                assert 4*n<=(max(v)+2)*ml*ml and 2*n<=(max(v)+2)*r
                words+=1
            grids+=1
    print('PASS exact lattice minima and reversal:',grids,'reduced grids,',words,
          'finite words including all alternative endings in 1.')

if __name__=='__main__':
    paths()
    finite_minima()
    grid_review()
