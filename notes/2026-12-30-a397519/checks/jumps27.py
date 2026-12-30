"""Exact comparisons for (108)-(112), including an upper bound on the root.
Checks low-mask containment and the projected path count directly.
"""
from math import isqrt
from fractions import Fraction as F
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O")

def N(x,s):
    return x>>s | x<<s

def submasks(x):
    y=x
    while True:
        yield y
        if not y:return
        y=x&(y-1)

def highroot():
    # Weight generating function G with Fibonacci square roots,
    # rounded upwards. Beyond term 100 use sqrt(f_n)<=sqrt(2)^n.
    Q=F(1914606,1000000)
    x=1/Q
    a,b=1,1
    S=0
    prec=10**14
    for j in range(1,101):
        S+=F(1+isqrt(a*prec**2),prec)*x**j
        a,b=b,a+b
    y=x*F(1415,1000)
    assert y<1
    S+=y**101/(1-y)
    assert x*S*S<1
    print('Fibonacci series certified, gap exceeds',int((1-x*S*S)*10**12),'units of 1e-12')
    return Q

def upper():
    Q=highroot()
    z=F(43,100)
    scale=10**9
    D=(1-z)**2+4*z**2
    root=F(1+isqrt(int(D*scale**2)),scale)
    lam=(1+z+root)/2
    assert root**2>D
    # Block check using integer powers, with no floating logarithms.
    # Reduce complexity by using the fifth decimal rounded up.
    t=F(int(lam*10**6)+1,10**6)
    assert lam<t
    assert t.numerator**100000*100**37501 < (t.denominator**100000*43**37501 << 75631)
    assert 75631+24300<100000
    assert Q.numerator**26000 < Q.denominator**26000 << (100000-75631)
    phi=F(1618033,10**6)
    assert phi*phi<phi+1
    assert 2**694 < phi**1000
    assert Q**740 < phi**1000
    assert phi**100000 > 2**69424
    assert Q**74000 < 2**69400
    print('rational checks PASS for .75631, 1.243, 1.260, 1.694, 1.740, .69424')

def test():
    count=pairs=0
    for k in range(6,14):
        full=(1<<k)-1
        for s in (1,2):
            for W in range(1<<k):
                L=full&~N(full^W,s)
                for j in range(2*s,k-2*s):
                    assert (N(L,s)>>j)&1 == ((W>>j)&1 & ((W>>(j+2*s))|(W>>(j-2*s))))
                for A in submasks(L):
                    assert not (N(A,s) & (full^W))
                    assert not (N(A,s)&~N(L,s))
                    count+=1
                if s==2 and not W&(W>>4):
                    assert L.bit_count()<=4
                    pairs+=1
            # Recompute the complete product over chains and compare
            # against the direct midpoint sum, using integer weights.
            t=1
            for i in range(2*s):
                a=b=1
                for _ in range(i+2*s,k,2*s):
                    a,b=100*a+43*b,43*(a+b)
                t*=a+b
            interior=full & ~((1<<s)-1) & ((1<<(k-s))-1)
            sums=0
            for A in range(1<<k):
                d=(N(A,s)&interior).bit_count()
                sums+=43**d*100**(k-2*s-d)
            assert sums==t
    print('neighbour subsets',count,'paired central cases',pairs,'transfer checks',16)
    print('jumps27 PASS')

upper()
test()

