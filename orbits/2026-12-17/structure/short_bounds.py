#!/usr/bin/env python3
"""Interval proof for short coordinate orbits with unrestricted row permutations.
Only fixed integers and rational arithmetic are used for pass/fail.
Run with standard Python 3.10+ next to certify.py.
"""
from certify import S, neglog, groups, spectra, entropy, validate
from functools import lru_cache
from fractions import Fraction as F
import json

# At an endpoint k/grid, compute all normalized scores and derivatives.
# Lower/upper fixed-point numbers use a common unit 1/S.
def mul(b,l,h):
    return (b*l,b*h) if b>=0 else (b*h,b*l)
def up(a,b):
    return -((-a)//b)
@lru_cache(None)
def endpoint(k,den):
    assert 0<2*k<den
    h1,h2=entropy([k,den-k],den)
    lo1,hi1=neglog(k,den);lo0,hi0=neglog(den-k,den)
    hp1=lo1-hi0;hp2=hi1-lo0
    values=[]
    for name,j,spec in DATA:
        pol=[k**a*(den-k)**(j-a) for a in range(j+1)]
        der=[(a*k**(a-1)*(den-k)**(j-a) if a else 0)
             -((j-a)*k**a*(den-k)**(j-a-1) if a<j else 0) for a in range(j+1)]
        den0=j*den**j
        @lru_cache(None)
        def term(v):
            y=sum(a*b for a,b in zip(pol,v))
            dy=sum(a*b for a,b in zip(der,v))*den
            l,r=neglog(y,den0)
            a,b=mul(dy,l,r)
            return y*l,y*r,a,b,dy
        avg=[0,0,0,0]
        for ix,(sp,mass) in enumerate(spec.items()):
            v=[0]*5
            for vec,count in sp:
                v=[x+count*y for x,y in zip(v,term(vec))]
            assert v[-1]==0
            d=den0*j
            # entropy derivative is sum (P') (-log2 P), since sum P'=0.
            val=(v[0]//d-h2, up(v[1],d)-h1, v[2]//d-hp2, up(v[3],d)-hp1)
            values.append((0,name,ix,*val))
            avg=[x+mass*y for x,y in zip(avg,val)]
        mass=1<<j
        values.append((1,name,-1,avg[0]//mass,up(avg[1],mass),
                       avg[2]//mass,up(avg[3],mass)))
    return values

@lru_cache(None)
def best(k,den,idx):
    values=[a for a in endpoint(k,den) if a[0]==idx]
    return (max(a[3] for a in values),max(a[4] for a in values))

def Dhi(t,p,den):
    # Upper bound in bits for binary divergence at t/den from p/den.
    assert 0<p<=t<den
    return up(t*(neglog(p,den)[1]-neglog(t,den)[0])+
              (den-t)*(neglog(den-p,den)[1]-neglog(den-t,den)[0]),den)

def run(idx,lo,hi,t0):
    # Grid 1/1000 for the two-variable comparison and curvature near the diagonal.
    g=1000
    # Uniform upper bound on the second derivative on [0.06,0.135].
    # 2*j*(j-1)*log2((1-v)/v) + 1/(v(1-v) ln2), with j<=7.
    # (1-v)/v <= 47/3 <16, ln2>2/3.
    curvature=363
    assert 2*7*6*4+F(3,2)/F(60*940,g*g)<curvature
    # If t-p<=.005 then D'_t <= (t-p)/(p(1-t) ln 2) < .15.
    assert F(5*g,60*(g-135))*F(3,2)<F(15,100)
    # Any active score at v>=p is <= its value at the left grid point.
    # Scores <= .27 at the left endpoint cannot reach the target.
    assert best(hi,g,idx)[0]*100>28*S
    assert 27*S//100+max(Dhi(k+5,k,g) for k in range(lo,hi+1))+1 < 28*S//100
    derivmax=-10*S
    near=0
    for v in range(lo,hi+5):
        for kind,name,no,l,h,dl,dh in endpoint(v,g):
            if kind!=idx or h*100<=27*S:continue
            near+=1
            derivmax=max(derivmax,dh)
            assert dh*g + curvature*S + 150*S < 0,(v,name,no,dh/S)
    # Off diagonal. For p in [i,i+1]/g, t in [j,j+1]/g with t-p>.005
    # necessarily j>=i+5. The endpoint scores and divergence are monotone.
    far=0;gap=S
    for i in range(lo,hi):
        base=best(i+1,g,idx)[0]
        for j in range(i+5,t0):
            margin=base-best(j,g,idx)[1]-Dhi(j+1,i,g)
            gap=min(gap,margin)
            assert margin>0,(idx,i,j,margin/S)
            far+=1
    # For larger x the independent-flip outer test at t0 suffices.
    # Subdivide boundary p cells adaptively if the coarse check is inconclusive.
    def check(i,den):
        t=t0*den//g
        hy=entropy([t,den-t],den)[0]
        lower=best(i+1,den,idx)[0]
        margin=lower-(S-hy+Dhi(t,i,den))
        if margin>0:return margin,1,den
        assert den<g*64,(idx,i,den,margin/S)
        a,b,c=check(2*i,den*2);d,e,f=check(2*i+1,den*2)
        return min(a,d),b+e,max(c,f)
    rhs=[check(i,g) for i in range(lo,hi)]
    return dict(p=[f"{lo}/1000",f"{hi}/1000"],t0=f"{t0}/1000",
                near_score_intervals=near,upper_bound_on_endpoint_derivative=derivmax/S,
                off_diagonal_rectangles=far,off_diagonal_minimum_margin=gap/S,
                outer_test_intervals=sum(t[1] for t in rhs),
                outer_test_smallest_margin=min(t[0] for t in rhs)/S,
                largest_denominator=max(t[2] for t in rhs))

if __name__=="__main__":
    if not __debug__:raise SystemExit("Never use -O")
    DATA=[]
    for name,g in groups():
        if len(g)<=7:
            validate(g)
            DATA.append((name,len(g),spectra(g)))
    assert len(DATA)==9
    result=dict(single=run(0,60,125,200),count=run(1,104,125,250))
    for k in [100,104,110,125]:
        a=best(k,1000,0);b=best(k,1000,1)
        h=entropy([k,1000-k],1000)
        result[str(k)]={"A":a[0]/S,"B":b[0]/S,"C":1-h[1]/S,
                        "C_minus_B":(S-h[1]-b[1])/S}
    print(json.dumps(result,indent=2))
