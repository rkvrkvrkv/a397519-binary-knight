"""Exact rational bounds for the new structural results. No imports from previous checks."""
from fractions import Fraction as F
from math import isqrt
from pathlib import Path
import json
if not __debug__: raise RuntimeError('Assertions required')
def su(t):
    t=F(t); d=10**30
    return F(1+isqrt(t.numerator*d*d//t.denominator),d)
t=su(8);t0=t-F(1,10**30)
assert t0*t0<8<t*t
r=t/4; r0=t0/4
U=F('2.07266125466431');l=F('.0726168')
k=F('1.87110')/t0
assert F('1.531')+(su('.366')+su('.002'))**2<F('1.955')
assert t-2-l+F('1.955')/4<F('1.25')
e=F('.0000443')
assert su((8*(F('3.25')+l/2)**2+32)*e)+4*e<F('.07260')
assert (2+l)>F('.30352')*(4+t)
e=F('.0292')
assert (F('3.25')+(2+l)/2)*su(8*e)<2+l
assert (2+t/2)*su(8*e)<4*(F('3.25')+(2+l)/2)
assert (F('.0001')+F('.5')-k*(t-2-l))*29100>F('2.25')+F('1.25')*k
assert F('1.32113')<53500*F('.0000248')
assert (F('1.51153')/F('1.518'))**2>2*F('.99574')-1
assert F('1.51153')+F('.00647')==F('1.518')
print('Transport, sectors, center response, and both cut bounds PASS')
src=Path(__file__).resolve().parents[1]/'lower'
def values(name):
    p,b,m,l,r1,h,w,z,u,v,n,no=[F(x,10**12) for x in json.loads((src/(name+'.json')).read_text())['params']]
    return r1,n,(1-w*w)/(1+w*w),2*w/(1+w*w)
r1,n,c,s=values('witness')
def data(x):
    A=(x*c*r0+2*r1)/n; B=(x*s*r0+2*r1)/n
    a=A-2+2*r0; b=B-2-2*r
    return a,b,A,B,(x*(c+s)*r0+2*r1)/n
def bracket(x):
    a,b,A,B,_=data(x)
    assert a>0 and b>0
    return a*b*n*n-1+x*x,(a+F(1,10**27))*(b+F(1,10**27))*n*n-1+x*x
assert (r-r0)*(2+1/n)<F(1,10**27)
x0=F('.9278669523089968'); x1=x0+F(1,10**16)
assert bracket(x0)[1]<0<bracket(x1)[0]
a,b,A,B,J=data(F('.92786'))
eta=max(F(0),r1/n-2)
g0=su(a*b)-F(1,10**30)
assert a>2*r+eta and b>2*r+eta and eta<g0
test=1/(a-2*r-eta)+1/(b-2*r-eta)+2/(a*(1-eta/g0))
assert test<F('.90')
a,b,A,B,J=data(F('.75'))
assert A>8 and J>12 and B>3+4*r+1/(A-3+4*r0)
assert bracket(F('.90'))[1]<0
assert 1+4*r<4 and F(3)+4*F(185,49)/3 <12-4*r
assert F(3)+F(9,24)<1+4*r0
assert (1+F(4,7))**2+(1+F(1,7))**2==F(185,49)
print('Critical x separated between',x0,x1,'cofactor sufficient test < .90')
print('All unital channels controlled from x=3/4. Nonunital instability at x=9/10 PASS')
def score(name,u=None,v=None):
    vals=[F(x,10**12) for x in json.loads((src/(name+'.json')).read_text())['params']]
    p,b,m,l,r1,h,w,z,o1,o2,n,no=vals
    def trig(y):return (1-y*y)/(1+y*y),2*y/(1+y*y)
    def term(a,w,r,n):
        C,S=trig(a);c,s=trig(w)
        return C*c+S*s+r*(C+S)+n*(C*C-S*S)
    return 2*(1-m*(1+r1+n)-l*(1+h)+m*term(u or o1,w,r1,n)+l*term(v or o2,z,h,0))/(1+b),b/(1+b)
p,d=score('witness',F('.109147613384549'),F('.232281744337239'))
p0,d0=score('witness')
assert d==d0 and p-p0>F(6,10**26)
assert F('2.07261682935828667562384436665')<p+t0*d
print('Strict remeasurement gain > 6e-26, new score in',(p+t0*d)*10**28//1, 'units of 1e-28 rounded down to nearest integer on lower enclosure')
print('PASS')
# Graph counterexample
lam=F(1,10**7)
assert 8*lam*4/F('.8') == F('.002')**2
assert su(17)/5>F('.8')
assert (1+su(17)/3)*(2+F('.002'))<8
assert 2*32*lam/F('.7')+(16*lam/F('.7'))**2<F('.04')**2
assert (2*4+2*64)*F('.002')**2<F('.04')**2
assert 4*su(3)*F('.04')<F('.28')
assert 2*r0*4*r0/su(17)>F('.9')
print('Rewiring comparison PASS')
