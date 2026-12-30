"""Independent finite checks with integer and rational arithmetic only.
No Lean or numerical approximation is used here. This does not replace a proof.
"""
from fractions import Fraction as F
from itertools import product
from math import gcd

def digits(n, g):
    out = []
    while g:
        c, r = divmod(n, g)
        out.append(c)
        n, g = g, r
    return out

def direct(n, generators):
    """Integrate the squared count using products of uncentered indicators."""
    pts = [(i, i * g % n) for g in generators for i in range(n)]
    m = len(pts)
    first = sum((n-max(x,a)) * (n-max(y,b)) for x,y in pts for a,b in pts)
    mixed = sum((n*n-x*x) * (n*n-y*y) for x,y in pts)
    return F(first, n**2) - F(m*mixed, 2*n**4) + F(m*m, 9)

def saw_sum(n,g):
    return F(sum((2*i-n)*(2*(g*i % n)-n) for i in range(1,n)), 4*n*n)

def V(n,g):
    def B(j):
        return 6*j*j-6*n*j+n*n
    return F(sum(B(i)*B(g*i%n) for i in range(n)),36*n**3) + F(1,9)

def test_grids():
    count=0
    for n in range(2,33):
        for g in range(1,n):
            if gcd(n,g)!=1:
                continue
            v,d = V(n,g),saw_sum(n,g)
            plain=direct(n,[g])
            sym=direct(n,[g,n-g])
            assert plain == 3*v/4+(d+F(3,4))**2-F(5,72)+F(1,72*n*n)
            assert sym == v/2+F(29,12)-F(1,24*n*n)+F(n%2==0,8*n*n)
            assert plain-direct(n,[n-g]) == 3*d
            h=pow(g,-1,n)
            assert V(n,h)==v and V(n,n-g)==v
            cf=digits(n,g)
            assert (len(cf)%2==1) == (2*h<=n)
            assert abs(12*d + sum((-1)**(i+1)*c for i,c in enumerate(cf)))<=4
            count+=1
    print(f"PASS  {count} reduced grids with 2 <= N <= 32, exact ordinary and reflected integrals")

def test_paths():
    count=0
    for k in range(3,10):
        for t in range(1,7):
            for moves in product('LR',repeat=t):
                x=y=n=1
                a=b=c=0
                for move in moves:
                    if move=='L':
                        x,y,n,a,b,c=y,n,k*y*n-x,-b,-c,1-a
                    else:
                        x,y,n,a,b,c=x,n,k*x*n-y,-a,-c,1-b
                g=x*pow(y,-1,n)%n
                assert 0<x<=y<n and x*x+y*y+n*n+k==k*x*y*n+3
                assert gcd(n,g)==gcd(x,y)==1 and n>=(k-1)**t
                cf=digits(n,g)
                assert max(cf)<=100*k
                if set(moves)=={'R'}:
                    assert cf==[k-2,1]*(t-1)+[k-1] and c==(t+1)//2
                if set(moves)=={'L'}:
                    assert c==int(t%6 in (1,2,3))
                    if k>=4:
                        assert (len(cf)%2==1)==(t%6<=2)
                alt=sum((-1)**(i+1)*d for i,d in enumerate(cf))
                bound=F(k*(k-3)*(n-1),(k-2)*n)
                assert abs(alt+2*(k-3)*c)<=4+bound
                if n<5000:
                    assert abs(12*saw_sum(n,g)-2*(k-3)*c)<=bound
                count+=1
    print(f"PASS  {count} labeled paths for 3 <= k <= 9, depths 1 through 6")

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError("Do not run with assertions disabled")
    test_grids()
    test_paths()
