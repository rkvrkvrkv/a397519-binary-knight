"""Width comparison. All comparisons use integers or fractions, including the witness."""
from fractions import Fraction as F
from decimal import Decimal as D, getcontext
from pathlib import Path
from math import isqrt
import runpy
if not __debug__: raise RuntimeError("Enable assertions")
getcontext().prec=47
def pr(a):return D(a.numerator)/D(a.denominator)
P=10**62
r=F(isqrt(2*P**2),P)
R=r+F(1,P)
assert r*r<2<R*R
def lower(w):return 2+F(61,1000)*(2*w-2)
def upper(w):return (16+14*w)/17
def new(w):return 2*w-F(250000000,330791613)
T=runpy.run_path(str(Path(__file__).parent/'bracket'/'components.py'))['total']
def score(w):return T.a+w*T.b
assert T.b>0 and score(r)>F('2.07261202678387644') and new(R)<F('2.07266431161828')
O=upper(r)-lower(R),upper(R)-lower(r)
N=new(r)-score(R),new(R)-score(r)
print('public lower, upper',pr(lower(r)),pr(upper(R)))
print('v5 lower, upper',pr(score(r)),pr(new(R)))
print('widths, old',pr(O[0]),pr(O[1]),'new',pr(N[0]),pr(N[1]))
for name,(lo,hi) in [('V',(F('2.07266445327026')-F('2.07260568944824'),)*2),
                     ('A4',(F('2.07266445212790')-F('2.07260857264240'),)*2),
                     ('v5 outward',(F('2.07266431161828')-F('2.07261202678387'),)*2),
                     ('v5 full',N)]:
    l,h=O[0]/hi,O[1]/lo
    print(name,pr(l),pr(h))
    if name=='A4': assert F('989.43')<l<=h<F('989.44')
    if name.startswith('v5'): assert F('1057.45537')<l<=h<F('1057.45538')
print('bounds at 2.08',pr(1-F('.661583226')*(2*R-F('2.08'))),pr(1-(2*r-F('2.08'))/(2*(2*R-score(r)))))
assert 1-F('.661583226')*(2*R-F('2.08'))>F('.504853168')
assert 1-(2*r-F('2.08'))/(2*(2*R-score(r)))<F('.504887422')
assert 2*(F('2.07272842')-new(R))>F('.0001282167')
print('PASS')
def u6(w):return 2*w-F(25000000,33079031)
w6=u6(r)-score(R),u6(R)-score(r)
print('U6 width ratio vert F(2.08)',*[pr(a) for a in [u6(R),w6[1],O[0]/w6[1],O[1]/w6[0],w6[1]/(2*(2*r-score(R))),1-F('.66158062')*(2*R-F('2.08'))]])
assert u6(R)<F('2.07266133462979') and 0<w6[0]<=w6[1]<F('.000049308')
assert F('1121.29982')<O[0]/w6[1]<=O[1]/w6[0]<F('1121.29983')
assert w6[1]/(2*(2*r-score(R)))<F('.000032619')
assert 1-F('.66158062')*(2*R-F('2.08'))>F('.504855118')
print('PASS v6 width and ratio')
print("Above, U6 denotes the incoming audit, before the slope refinement.")
def final(w):return 2*w-F(2500000,3307903)
width=final(r)-score(R),final(R)-score(r)
assert F("2.07266131178250")<final(r)<final(R)<F("2.07266131178251")
assert F('1121.81963')<O[0]/width[1]<=O[1]/width[0]<F('1121.81964')
assert width[1]/(2*(2*r-score(R)))<F('.000032604')
assert 1-F('.66158060')*(2*R-F('2.08'))>F('.504855133')
print('PASS final version 6 U, width, ratio',pr(final(R)),pr(width[1]),pr(O[0]/width[1]))
