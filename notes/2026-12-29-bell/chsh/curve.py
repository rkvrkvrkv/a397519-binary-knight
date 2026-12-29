"""Rational audit of the outward envelope. Depends mathematically on both proofs."""
from fractions import Fraction as Q
from math import isqrt
if not __debug__: raise RuntimeError("Enable assertions")
n=10**55
a=isqrt(8*n*n)
assert a*a < 8*n*n < (a+1)**2
L,U=map(Q,('2.07261682935828','2.07266125466431'))
k=Q(13231611,20000000)
assert U-L==Q('0.00004442530603')
for t in (Q(a,n),Q(a+1,n)):
    assert L<t-1/(2*k)<U<t
    def P(v,r):return Q(1,2)+max(0,v-r)/(2*(t-r))
    assert P(t,L)==P(t,U)==1
    assert P(L,L)==P(L,U)==Q(1,2)
    d=P(U,L)-P(U,U)
    assert d==(U-L)/(2*(t-L)) < Q('0.00002938920')
    assert d/2<Q('0.00001469460')
    v=Q('2.08')
    assert Q('.50485517')<P(v,U)<P(v,L)<Q('.50488428')
print('PASS: outward rounding, maximal envelope width and midpoint error, example at 2.08')
