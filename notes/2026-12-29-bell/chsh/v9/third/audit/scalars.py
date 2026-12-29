"""Directed rational checks for constants in central-atom.md. Stdlib only."""
from fractions import Fraction as Q
from math import isqrt
if not __debug__: raise RuntimeError("Enable assertions")
def sqrt_up(x):
 n=10**14
 return Q(1+isqrt(x.numerator*n*n//x.denominator),n)
def sqrt_lo(x):return sqrt_up(x)-Q(1,10**14)
U=Q('2.072661312')
L0=Q('2.072612')
t=sqrt_up(Q(8))
T=sqrt_lo(Q(8))
assert t-Q(2500000,3307903)<U
d=Q('.29065'); X=Q('.99233'); N=Q('1.51153'); l=Q('.81'); e=Q('.00384')
assert 4*(U-2)<d
assert 4*(U-2)/(1-2/T)<X
assert 2*(T-U)>N
assert d+X/(2*l)-(1-l/2)*N<e
assert e/(1-l/2)<Q('.00647')
assert (N-d)**2/N>Q('.986')
assert 2*(d-(1-2/T)*Q('.986'))<Q('.004')
for slo,shi,V,P in [(0,'.005','.366','.445'),('.005','.0065','.325','.400')]:
 slo,shi,V,P=map(Q,(slo,shi,V,P))
 eps=e-Q('.595')*slo
 assert (sqrt_up(eps)+sqrt_up(eps+d))**2<V
 assert (sqrt_up(V)+sqrt_up(e))**2<P
 value=2*Q('1.518')+6*shi+P+sqrt_up((8*P+18*V)*shi)
 print('q_arm <',float(value))
 assert value<Q('3.737')
assert L0-Q('3.737')/4>Q('.40')*t
globalbound=Q('3.062')+6*Q('.366')+Q('.002')+2*sqrt_up(Q('.732')*Q('.004'))
assert globalbound<Q('5.37')
assert L0-Q('5.37')/4>Q('.25')*t
print('q_any <',float(globalbound))
L=Q('.732778'); K=Q('3.82874'); D=Q('.0015')
D0=D+11*(1-L)-K/2
assert D0>0
assert L0/t>L
m=(11/T-K/(2*(t-L0)))/D0
assert m<Q('1.32113')
assert 1-Q('1.32113')*(t-L0)>Q('.00146')
print('m/h <',float(m))
print('central mass >',float(1-Q('1.32113')*(t-L0)))
print('PASS')
