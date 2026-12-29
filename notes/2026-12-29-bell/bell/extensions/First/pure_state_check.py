#!/usr/bin/env python3
"""Rational stress tests of the exact pure-state inequalities.

Standard library only. Tests the sharp endpoint substitutions, the two
affine supports, and the block estimate for arbitrary nonnegative prefix
data satisfying the comparison. The proof in the paper works for all n.
"""
from fractions import Fraction as Q
import random
import sys

if not __debug__:
    raise RuntimeError("Enable assertions for the test")

def parameters(n,binary):
    t=min(Q(1,2),Q(4*n,(4*n+1)*(n-1))) if binary else Q(1,max(2,n-1))
    u=t*t/(n+1) if binary else min(t*t,(1-t)**2/(n+1))
    a=1-Q(1,n)
    v=t*t-u
    V0=a/(n+1)
    assert 1-V0==Q(n*n+1,n*(n+1))
    supports=((u,Q(0)),(t*t+v/n,v/n))
    for V,cost in ((0,0),(V0,u/(n+1)),(a,t*t)):
        assert max(s*V/a-c for s,c in supports)==cost
    assert (3*t/2)*(1+Q((n-1)*(n-2),2))<=Q(3*n,4)
    return t,a,u,v,supports

def check_abstract(n,binary,rng):
    t,a,u,v,supports=parameters(n,binary)
    b=n
    l=n*3
    # Positive cut increments and squared residuals in one basis.
    delta=[0]+[rng.randint(0,5) for j in range(l)]
    z=[0]*(l+2)
    for j in range(l,0,-1):
        z[j]=z[j+1]+delta[j]
    E=0
    leak=0
    prefix=[0]
    for j in range(1,l+1):
        A=rng.choice((0,0,0,1))*Q(rng.randint(0,8),n**3)
        E+=z[j]**2*A
        prefix.append(prefix[-1]+A)
        s,r=divmod(j,n)
        g=u*r+v*max(0,r-s)
        for theta,c in supports:
            assert theta*r<=g+c*j
        ell=max(0,g-prefix[j])/(3*b*t)
        leak+=delta[j]**2*ell
    V=0
    for p in (1,n+1,2*n+1):
        V+=sum(x*x for x in z[p:p+n])-Q(sum(z[p:p+n])**2,n)
    mass=sum(x*x for x in z)
    assert 0<=V<=a*mass
    assert sum(delta[j]*delta[k]*prefix[min(j,k)]
               for j in range(1,l+1) for k in range(1,l+1))==E
    W=2*leak
    for theta,c in supports:
        assert theta*V<=a*(E+c*mass+3*b*t/2*(1+Q((n-1)*(n-2),2))*W)

def main(maxn=32):
    rng=random.Random(314159)
    tests=0
    for n in range(2,2049):
        for binary in (True,False):parameters(n,binary)
    for n in range(2,maxn+1):
        for binary in (True,False):
            for _ in range(4):
                check_abstract(n,binary,rng)
                tests+=1
    print("Both endpoint formulas checked for 2 <= n <= 2048")
    print("Random exact prefix tests",tests)
    print("Random test dimension interval 2 through",maxn)
    print("PASS")

if __name__=="__main__":
    main(int(sys.argv[1]) if len(sys.argv)>1 else 32)
