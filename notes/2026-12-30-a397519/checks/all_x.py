"""Exact interval certificate for the unconditional one-parity count. No R3 import."""
from fractions import Fraction as F
import math
for e in [0,1]:
    # low leading bit at relative weight 1/2 can vary in family A.
    for left,right,p,h in [(0,F(1,3),0,0),(F(1,3),F(2,3),F(3,2),0),(F(2,3),1,0,2)]:
        b=5+2*e
        slope=p*(1+e)+h
        offset=F(b)-F(p)*(1+e)/3 if not h else b+F(1+e,2)-F(2,3)*h
        # minimum of squared ratio occurs at endpoint or stationary point
        x=[left,right]
        if slope:
            t=offset/slope-2
            if left<t<right:x.append(t)
        def value(t):
            return F((offset+t*slope)**2,(1+e)*(1+t))
        v=min(map(value,x)); print(e,left,right,v); assert v>=F(363,20)
for k in range(1,26):
    E=sum(1<<i for i in range(0,k,2))
    O=(1<<k)-1-E
    family=set()
    for P in (E,O):
        z=P
        while True:
            family.add((2<<k)-1-z)
            if not z:break
            z=(z-1)&P
    m,e=divmod(k,2)
    base=(5+2*e)*(1<<m)-k-4
    assert base==1+sum((1<<(j//2))+(1<<((j+1)//2))-1 for j in range(k))
    assert len(family)==(1<<m)+(1<<(m+e))-1
    # right limit X up to the next integer included, before it joins the count
    for i,X in enumerate(sorted(family)+[2<<k]):
        assert 20*(base+i+k+5)**2 >= 363*X
print("c^2 = 363/20, c =",math.sqrt(363/20),"PASS")

