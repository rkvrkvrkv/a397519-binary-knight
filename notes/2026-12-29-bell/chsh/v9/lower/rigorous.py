"""Independent v9 certificate for the lower bound. Python >= 3.9, no packages.
Multivariate tests use a centered Taylor box in x with signed first-order
terms, then exact changes of variables over nonnegative quadrants for (s,t).
All paths relative to this file.
"""
import json
from pathlib import Path
from math import isqrt, comb
from fractions import Fraction
if not __debug__: raise RuntimeError("Python -O disables proofs")
B=10**54

class I:
    __slots__=('l','u')
    def __init__(self,l,u=None):
        self.l=l; self.u=l if u is None else u
        assert type(l) is int and type(self.u) is int and l<=self.u
    def __neg__(a):return I(-a.u,-a.l)
    def __add__(a,b):
        if type(b) is P:return NotImplemented
        b=D(b);return I(a.l+b.l,a.u+b.u)
    __radd__=__add__
    def __sub__(a,b):return a+(-b)
    def __rsub__(a,b):return b+(-a)
    def __mul__(a,b):
        if type(b) is P:return NotImplemented
        b=D(b)
        w=a.l*b.l,a.l*b.u,a.u*b.l,a.u*b.u
        return I(min(w)//B,-((-max(w))//B))
    __rmul__=__mul__
    def __truediv__(a,b):
        b=D(b);assert b.l>0
        return a*I(B*B//b.u,-((-B*B)//b.l))
    def __rtruediv__(a,b):return D(b)/a
    def __pow__(a,j):
        if j==0:return D(1)
        if j==1:return a
        if j==2:return I(0 if a.l<=0<=a.u else min(a.l*a.l,a.u*a.u)//B,-(-a.mag()**2//B))
        assert j>0
        return a**(j//2)*a**(j-j//2)
    def mag(a):return max(-a.l,a.u)
    def sqrt(a):
        assert a.l>=0
        return I(isqrt(a.l*B),isqrt(a.u*B)+1)
    def __repr__(a):return str((a.l/B,a.u/B))

def D(n):
    if type(n) is I:return n
    if type(n) is int:return I(B*n)
    z=Fraction(n)*B
    assert type(n) is str and z.denominator==1
    return I(z.numerator)
def pos(*w):assert min(t.l for t in w)>0,w
def mx(a,b):return I(max(a.l,b.l),max(a.u,b.u))
def sq(a):return a**2

class P:
    # ordinary ascending powers of u in [-1,1]
    def __init__(a,*q):a.c=list(map(D,q))
    def __neg__(a):return P(*[-b for b in a.c])
    def __add__(a,b):
        if type(b) is not P:b=P(b)
        z=a.c+[D(0)]*max(0,len(b.c)-len(a.c))
        for i,k in enumerate(b.c):z[i]=z[i]+k
        return P(*z)
    __radd__=__add__
    def __sub__(a,b):return a+(-b)
    def __rsub__(a,b):return b+(-a)
    def __mul__(a,b):
        if type(b) is not P:b=P(b)
        z=[D(0)]*(len(a.c)+len(b.c)-1)
        for i,k in enumerate(a.c):
            for j,h in enumerate(b.c):z[i+j]+=k*h
        return P(*z)
    __rmul__=__mul__
    def __truediv__(a,b):return a*(D(1)/b)
    def __pow__(a,j):
        assert j==2;return a*a
    def bound(a,sign=0):
        v=a.c[0]
        if len(a.c)>1 and sign:v+=sign*a.c[1]
        r=sum(t.mag() for t in a.c[1+int(bool(sign)):])
        return v+I(-r,r)

zero=D(0)
