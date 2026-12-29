#!/usr/bin/env python3
"""Exhaustive integer check in the exact synchronous ternary formula.

Requires ternary_balanced_check.py. No third-party packages.
"""
from itertools import permutations, product
try:
    from ternary_endpoint_check import parameters, seeds, seed, power
except ImportError:
    from ternary_balanced_check import parameters, seeds, seed, power

if not __debug__:
    raise RuntimeError("Enable assertions for the test")

def ranks(m):
    j,r=divmod(m,3)
    if r:
        row=(j+1,j+int(r==2),j)
        yield from product(sorted(set(permutations(row))),repeat=3)
    else:
        z=(j,j,j)
        yield z,z,z
        for i in range(3):
            for row in permutations((j+1,j,j-1)):
                p=[z,z,z]
                p[i]=row
                yield tuple(p)

def main():
    for n in range(2,9):
        k=2*n-1
        T=max(2,n-1)
        upper=(n-1)*(n+1)**2//(T-1)**2
        u,v,l=parameters(n,k)
        ncand=0
        passed=[]
        for m in range(n+1,upper+1):
            for p in ranks(m):
                ncand+=1
                assert all(sum(row)==m and min(row)>=0 for row in p)
                assert sum(x*x for row in p for x in row)<=m*m+2
                D=sum(u[i]*y+v[i]*z for i,(x,y,z) in enumerate(p))-l*m
                if m*(T-1)<=abs(D)*(n+1) and D*D < m*(m%n):
                    passed.append((m,D,p))
        name,h,word=seeds[3]
        assert name=="C"
        expected=[(n+1,1-T,power(seed(word),k-h))] if n<=4 else []
        assert passed==expected
        print("n=%d m_max=%d rank_arrays=%d passing=%s" %
              (n,upper,ncand,[(m,D) for m,D,p in passed]))
    print("PASS")

if __name__=="__main__":
    main()
