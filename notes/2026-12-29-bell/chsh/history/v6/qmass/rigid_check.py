"""Exact rational checks of numerical constants in rigid.tex."""
from fractions import Fraction as F
import math

if not __debug__:
    raise RuntimeError("Assertions must be enabled")

def rootbounds(n):
    scale=10**60
    a=math.isqrt(n*scale**2)
    assert a*a < n*scale**2 < (a+1)**2
    return F(a,scale), F(a+1,scale)

q,Q=rootbounds(2)
r3,R3=rootbounds(3)
r5,R5=rootbounds(5)
c=1-1/q
C=1-1/Q
kU=F(33079031,50000000)
ulow=1-(8*(Q-1)*kU-2)/c
uhigh=1-(8*(q-1)*kU-2)/C
assert F(".34349684148858")<ulow<uhigh<F(".34349684148859")
cost=F(".3435036")
assert C*(cost-ulow)/4<F(".000000495")
assert 4*Q*C*(cost-ulow)<F(".00335")**2
assert 2*Q-1/(2*kU)<F("2.07266133462979")
# Stability argument
assert 4*Q + 2*Q + Q+1<11
assert 2*Q + Q < F('4.25')
assert (17-11)**2>4*(1+Q)**2*Q
assert 3+Q<F('4.42')
assert F("4.42")**2+2*11**2+4*F("4.25")**2+2*17**2<32**2
assert 32*R3<F("7.45")**2 and 4*Q+8<F("3.70")**2
assert R3/2*12<11 and R3/2*4<4
# Endpoint frame constraints
moment=1-F(".34349")
m=1-C*moment
variance=moment-m*m
assert variance<F(".00412")
assert variance/(variance+(c*moment)**2)<F(".101")
# Interior price radius
s,S=r5-2,R5-2
assert (1-s)*(1+S)**2/(3+s)<F(".361")
k=(2+C*F(".658"))/(8*(q-1))
assert k<F(".662")
a=F(".508")
assert 4*F(".361")*F(".662")*(2*Q)*(a*a/2-a**4/24+a**6/720)<F(".342")
print("Endpoint, stability and omitted-price constants pass exact rational checks.")
k6=F(3307903,5000000)
lo=1-(8*(Q-1)*k6-2)/c
hi=1-(8*(q-1)*k6-2)/C
assert F(".34349706776275")<lo<hi<F(".34349706776276")
assert C*(cost-lo)/4<F(".000000479")
assert C*(cost-lo)<F(".000001914")
assert 4*Q*C*(cost-lo)<F(".00329")**2
assert 2*Q-1/(2*k6)<F("2.07266131178251")
assert 1/(8*Q*k6)>F(".13360")
assert 1/(2*k6)/(Q+1/(4*k6))>F(".42172")
print("Stronger constants for version 6 passed.")
