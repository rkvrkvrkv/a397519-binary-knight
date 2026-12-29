"""Exact score, low-center, and v5 perturbation tests. Standard Python only."""
from fractions import Fraction as F
from pathlib import Path
import json
from candidates import R, trig, tables, low
if not __debug__:raise RuntimeError("Enable asserts")
R1=R+F(1,10**24)
assert 2*R**2<1<2*R1**2
U=F("2.07266431161828")
assert 2*(2*R1)-F(250000000,330791613)<U
for name,left,right in [('left','.0787','.09'),('base','.09','.1'),('right','.1','.1126')]:
    p,b,m,r,n,tw=map(F,tables[name])
    q=1-p-m*(1+r+n)
    lo=min(low(name,F(x)) for x in (left,right))
    assert lo>F('2.07269')
    assert q/2>2*m*(r+n)
    d=F('.9')
    a=(1-r*(1+1/d))/2-n*R1
    A=p*(1-R1)+q/4-m/(8*a)
    B=q-b-m*r*(2*d-1)
    assert min(q,a,A,B,4*A*B-q*q)>0
    delta=(lo-U)/(2*U)
    assert delta>F('.00000619')
    print(name,'endpoint score min, low det, displacement',float(lo),float(4*A*B-q*q),float(delta))
assert low('base',F('.0957962'))>F('2.07272842')
assert low('right',F('.109707509007'))>F('2.07271416')
data=[626523237785,90868906918,55277968116,31614039076,114093804418,103138564598,87534309763,206176415014,109707509007,231041373254,50485131300,0]
p,b,m,m2,r,r2,w,w2,a,a2,n,n2=(F(i,10**12) for i in data)
q=1-p-m*(1+r+n)-m2*(1+r2+n2)
def add(w):return R1*sum(trig(w))
A=q+m*add(w)+m2*add(w2)
k=2*p*(1-R1)
assert k>A
gap=(k-A)**2/(2*k)
dist=gap/(2*p+q+m+m2)
assert dist>F('.00027')
print('v5 actual angle, flag loss, distance bound',float(a),float(gap),float(dist))
cw,sw=trig(w)
rot=R*(cw-sw)*(r+R*(cw+sw)/4)
assert rot>2*n and r*r>5*n*n
print('rotation tests',float(rot-2*n),float(r*r-5*n*n))
