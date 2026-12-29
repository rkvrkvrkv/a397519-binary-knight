#!/usr/bin/env python3
"""Check bounds for the optional sparse prime-power marker construction.

No external packages are required. The in-paper proof is independent.
"""
from fractions import Fraction as Q
from math import lcm,prod,isqrt

if not __debug__:
    raise RuntimeError("Enable assertions for the test")

def t(n):
    return min(Q(1,2),Q(4*n,(4*n+1)*(n-1)))

def chain(ns):
    P=1
    H=Q(0)
    for n in ns:
        u=lcm(P,n)
        H+=(Q(1,P)-Q(1,u))*n**4*(n+1)/(t(n)**2)
        P=u
    return P,H

def check_small(ns):
    P,H=chain(ns)
    weights={n:t(n)**2/((n+1)*n**4) for n in ns}
    s=Q(0)
    for j in range(1,P):
        fail=[n for n in ns if j%n]
        assert fail
        s+=1/weights[fail[0]]
        assert weights[fail[0]]<=sum(weights[n] for n in fail)
    assert H==s/P

def main():
    for k in range(2,11):
        check_small(range(2,k+1))
        check_small(range(k,1,-1))
    primes=[q for q in range(101,200) if all(q%p for p in range(2,isqrt(q)+1))]
    P=prod(primes)
    assert len(primes)==21 and P>100**21>200**14
    print("Primes",primes)
    print("Product",P)
    ns=[]
    for j in range(7):
        ns.extend(p**(2**j) for p in primes)
        R,H=chain(ns)
        assert P**(2**j)==R
        assert R.bit_length()>=2**j
        if j==0: initial=H
        else: assert H-initial <= 42*sum(Q(200**14,P)**(2**k) for k in range(j))
        print("Round",j,"inputs",4*len(ns)+1,"bits in R",R.bit_length())
    for R in range(2,10000):
        assert Q(96,R*(2*R-1))<=Q(64,R*R)
    print("PASS")

if __name__=="__main__":
    main()
