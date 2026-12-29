#!/usr/bin/env python3
"""Check the all-rank binary formula by exact integer arithmetic.

The proof for all n,m is in the manuscript. These are finite tests.
No third-party packages are needed.
"""
from itertools import product
import sys

if not __debug__:
    raise RuntimeError("Enable assertions for the test")

def parameters(n):
    unit=16 if n==2 else (4*n+1)*(n-1)
    t=8 if n==2 else 4*n
    h=t//4
    L=unit+h//n
    a=n*unit
    c=a+L-t
    u,v=(h,0) if n%2==0 else (0,h)
    assert t==4*h and n*(L-unit)==h
    return unit,t,h,L,(a+u,a-u,-c-v,-c+v)

def ranks(d):
    k=d//2
    if d%2:
        yield from product((k,k+1),repeat=4)
    else:
        yield (k,)*4
        for i,s in product(range(4),(-1,1)):
            yield tuple(k+s*(j==i) for j in range(4))

def target(n,d):
    """Minimum d*F measured in units t^2/(n+1)."""
    s,r=divmod(d,n)
    c=min(s,r)
    return (n+1)*(r-c)+c

def main(nmax):
    kinds=[0]*3
    dps=0
    for n in range(2,nmax+1):
        unit,t,h,L,w=parameters(n)
        assert (unit+t)**2 >= 2*(n+2)*t*t
        assert (2*n+3)*(n-1)*t*t <= 4*unit*unit
        ell=(2*unit*n-(2*n-2)*h-t*n)**2
        if n>=5:
            assert ell >= (2*n-1)*(n-1)*t*t*n*n
        else:
            assert ell*(n+1)>=(2*n-1)*((n-2)*(n+1)+1)*t*t*n*n
        dp=[0]
        for d in range(1,4*n+16):
            val=dp[-1]+n+1
            if d>=n:val=min(val,dp[d-n])
            if d>=n+1:val=min(val,dp[d-n-1]+1)
            dp.append(val)
            assert target(n,d)==dp[d]
            dps+=1
            if d<=n:continue
            for r in ranks(d):
                p=r[0]+r[1]-d
                q=r[2]+r[3]-d
                if p<0 or q>0:continue
                kinds[p-q]+=1
                D=sum(a*b for a,b in zip(w,r))-t*d
                xi=D-(n*(p-q)*unit-d*L-q*(L-t))
                assert abs(xi)<=h
                if p-q==0:
                    assert abs(D)>=t*d
                if p-q==1:
                    assert abs(D)>=(d-n-1)*unit+t
                if p-q==2:
                    assert d%2 and xi==0
                assert D*D*(n+1)>=dp[d]*d*t*t
    print("Dimension interval 2 through",nmax)
    print("Rank arrays by p-q",kinds)
    print("Block optimization tests",dps)
    print("PASS")

if __name__=="__main__":
    main(int(sys.argv[1]) if len(sys.argv)>1 else 128)
