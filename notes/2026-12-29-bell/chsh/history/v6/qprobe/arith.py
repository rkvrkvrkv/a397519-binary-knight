"""Interval and Bernstein verification of a two-row CHSH obstruction.
Only the rational input tables are shared with v3. No differentiation
of the scalar objective or midpoint Taylor bounds. Standard Python 3.11+.
"""
import json,sys
from math import comb,isqrt
from pathlib import Path
from itertools import product
from fractions import Fraction as F
if not __debug__:raise RuntimeError('Assertions required')
U=10**36
class I:
    __slots__=('l','h')
    def __init__(s,l,h=None):
        s.l=l;s.h=l if h is None else h
        assert type(s.l)==int and type(s.h)==int and s.l<=s.h
    def __neg__(s):return I(-s.h,-s.l)
    def __add__(s,x):
        if type(x)==int:x=I(x*U)
        if type(x)!=I:return NotImplemented
        return I(s.l+x.l,s.h+x.h)
    __radd__=__add__
    def __sub__(s,x):return s+(-x)
    def __rsub__(s,x):return -s+x
    def __mul__(s,x):
        if type(x)==int:return I(s.l*x,s.h*x) if x>=0 else I(s.h*x,s.l*x)
        if type(x)!=I:return NotImplemented
        A=(s.l*x.l,s.l*x.h,s.h*x.l,s.h*x.h)
        return I(min(A)//U,-(-max(A)//U))
    __rmul__=__mul__
    def __truediv__(s,x):
        if type(x)==int:
            assert x>0
            return I(s.l//x,-(-s.h//x))
        assert x.l>0
        return s*I((U*U)//x.h,-((-U*U)//x.l))
    def __repr__(s):return str((s.l/U,s.h/U))
    def __abs__(s):return I(0,max(s.h,-s.l))
    def sqrt(s):
        assert s.l>=0
        return I(isqrt(s.l*U),isqrt(s.h*U)+1)
def n(x):return I(x*U)
def max2(a,b):return I(max(a.l,b.l),max(a.h,b.h))
def min2(a,b):return -max2(-a,-b)
def positive(*v):
    assert all(t.l>0 for t in v),v
def decimal(t):
    x=F(t)
    return n(x.numerator)/x.denominator
def param(i):
    assert type(i)==int
    return I(i*(U//10**12))
def trig(z):return (1-z*z)/(1+z*z),2*z/(1+z*z)
class Poly:
    """Enclosures of ordinary Bernstein coefficients on a segment."""
    def __init__(s,*B):s.b=B;s.d=len(B)-1
    def hull(s):return I(min(k.l for k in s.b),max(k.h for k in s.b))
    def __neg__(s):return Poly(*(-k for k in s.b))
    def __add__(s,x):
        if type(x)!=Poly:return Poly(*(z+x for z in s.b))
        if x.d>s.d:return x+s
        if x.d<s.d:x=x*Poly(*[n(1)]*(s.d-x.d+1))
        return Poly(*(i+j for i,j in zip(s.b,x.b)))
    __radd__=__add__
    def __sub__(s,x):return s+(-x)
    def __rsub__(s,x):return -s+x
    def __mul__(s,x):
        if type(x)!=Poly:return Poly(*(z*x for z in s.b))
        d=s.d+x.d;r=[n(0)]*(d+1)
        for i,k in enumerate(s.b):
            for j,h in enumerate(x.b):r[i+j]+=k*h*(comb(s.d,i)*comb(x.d,j))
        return Poly(*(z/comb(d,i) for i,z in enumerate(r)))
    __rmul__=__mul__
    def __truediv__(s,x):return Poly(*(z/x for z in s.b))
def ceiling(A,B,H):
    # Both terms are polynomials, H has positive controls.
    # A/H is a Bernstein-weighted mean of control ratios.
    assert A.d>=H.d and H.hull().l>0
    if A.d>H.d:H=H*Poly(*[n(1)]*(A.d-H.d+1))
    return max((x/y).h for x,y in zip(A.b,H.b))+B.h
