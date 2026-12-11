"""Finite consistency tests for Parity changes in A397519. No external dependencies."""
from math import gcd
from itertools import product


def intercepts():
    table={}
    for m in range(1,8):
        for n in range(1,9-m):
            g=gcd(8*m,4*n)
            if gcd(m,n)!=1 or m+n>g:continue
            def avoids(c,den):
                return not any(0<(c-den*(3*n-(a+1)*m))%(den*g)<den*(m+n) for a in (5,7))
            endpoints=[i for i in range(g) if avoids(i,1)]
            interiors=[i for i in range(g) if avoids(2*i+1,2)]
            if endpoints or interiors:table[m,n]=(g,endpoints,interiors)
            # All endpoints for the first four doublings lie on the 1/16 grid.
            # Test those endpoints and the intervening open components.
            for c in range(32*g):
                assert not all(avoids(c<<k,32) for k in range(5))
    assert table=={(1,1):(4,[1,3],[]),(2,1):(4,[2,3],[2]),
        (1,2):(8,[3,4,5,6],[3,4,5]),(3,2):(8,[3,4],[3]),(1,4):(8,[3,4],[3])}
    print('Intercept table and all four doublings verified over endpoints and interiors.')

def reindex():
    for k in range(3,11):
        for a in product((0,1),repeat=k):
            copied=[j+1-a[j] for j in range(k-1) if a[j]==a[j+1]]
            assert copied==sorted(set(copied))
            assert k-len(copied)==1+sum(x!=y for x,y in zip(a,a[1:]))
            for j in range(k-2):
                if a[j]!=a[j+1] or a[j]!=a[j+2]:continue
                target=2*j+3-a[j]
                assert target%2!=a[j+1]
                upper=[2*l+a[l] for l in (j+1-a[j],j+2-a[j])]
                lower=[2*l+1-a[l] for l in (j,j+2)]
                assert upper==[target-1,target+1]
                assert lower==[target-2,target+2]
    print('Reindexing and all four attacks checked on every assignment through 10 pairs.')


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    intercepts()
    reindex()
