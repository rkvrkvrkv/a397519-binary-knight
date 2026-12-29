"""Rational checks on the analytical estimates. These do not prove operator reductions."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import json
if not __debug__: raise RuntimeError("Enable assertions")
def sqrt_up(x):
    s=10**30
    y=F(1+isqrt(int(x*s*s)),s)
    assert y*y>x
    return y
r=F('.01'); e=sqrt_up(3*r)
c=1-r-2*e
assert c>F('.64') and e/c<F('.27')
t=F('.27')
assert 16*(1+2*((1+t*t)/(1-t*t))**2)/c<100
q=sqrt_up(F(2))
L=F(11,7)
# Use the elementary bound pi<22/7 and the identity 1/(1-1/sqrt(2))=2+sqrt(2).
cs=2+q
assert cs<F('3.42') and 4*L*(4*q+2*q*L)*cs<217
d=F('.006')
assert 2/(r-d)==500 and 1/d<500 and 4/d<667
assert 2*cs*100/d<114000 and 500*100==50000
assert F(667,4000)+(sqrt_up(F(114000))+sqrt_up(F(50000)))**2/400000<1
assert 4000*8*3+400000*217<10**8
assert 1-q/2>F('.2928')
assert (F('.2928')*(1-F('2.074')*(2*L)**2/(48*F('1.14')**2))/
    (4*F('2.073')*(F('1.14')+F(2,125))))>F(1,49)
assert F('.661')*(1-F('.00005588')*125**2)>F(1,49)
print("PASS curvature, dyadic sum, stopping, uniform mass, auxiliary growth")
zlo=F('2.07261202678387644')
k=F(json.loads((Path(__file__).parent/'upper'/'best.json').read_text())['k'])
assert F('.661')<k<F('.661583349')
zhi=2*q-1/(2*k)
assert zhi-zlo<F('.00005588')
def ceil(x,d=14):
    return -(-x*10**d//1)
print("strict upper rounded outward x1e14",ceil(zhi))
print("width x1e14 ceiling",ceil(zhi-zlo))
print("curve error x1e14 ceiling",ceil(F(1,2)-1/(4*k*(2*q-zlo))))
print("joint mass bound x1e12 lower", (zlo-F('2.072561100143'))*10**12//F('.0414'))
print("weighted sector bound x1e12 lower", (zlo-F('2.072561100143'))*10**12//F('.13'))

