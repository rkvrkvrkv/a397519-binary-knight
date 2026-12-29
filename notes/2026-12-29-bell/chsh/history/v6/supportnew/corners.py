"""Exact support checks on four corners. Reuses v5 Bernstein arithmetic."""
import sys, math
from fractions import Fraction as F
from pathlib import Path
import numpy as np
if not __debug__: raise RuntimeError("Enable assertions.")
top=Path(__file__).resolve().parents[1]
sys.path.insert(0,str(top/'upper'))
sys.dont_write_bytecode=True
sys.argv[1:]=[str(top/'upper'/'best.json')]
import positive as p
a,add,mul,poly,bern=p.a,p.add,p.mul,p.poly,p.bern
def local(j,l,left,ds,ts,identity=False):
    x=poly(left,1-left)
    X=add(poly(1),-x)
    D=poly(1) if identity else add(x,ds[j]*mul(x,X))
    r=ts[j]*X
    rr=mul(r,r)
    den=add(poly(1),rr)
    E=add(poly(1),-rr)
    V=2*(-1)**l*r
    q=mul(x,x)
    def pair(f,g):
        return a([bern(f,15),bern(g,15)])
    def trig(f):
        return pair(mul(f,add(poly(1),3*q)),mul(f,-2*q))
    ca=pair(mul(den,add(poly(1),-3*q)),mul(den,2*q))
    sa=pair(mul(den,-2*x),mul(den,2*x))
    A=trig(den)
    return (A,trig(mul(D,den)),ca,sa,[(trig(f),trig(mul(f,D))) for f in [E,V]])
def check(j,l,left,gap,ds,ts,k,identity=False,asym=False):
    ab=local(j,l,left,ds,ts,identity)
    cd=local(l,j,F(0),ds,ts)
    # For asymmetric one-side tests t_A=0 at all angles, t_B=ts[1].
    if asym:
        assert ds==[1,1] and ts[0]==0
        ab=local(0,l,left,ds,[0,0],identity)
        cd=local(1,j,F(0),ds,ts)
    den,A,c,s,rot=ab
    Den,B,C,S,Rot=cd
    outer=p.outer
    def cs(sign,i,h):
        r,t=rot[0][i],rot[1][i]
        R,T=Rot[0][h],Rot[1][h]
        return p.rt(outer(r,R)-outer(t,T)+sign*(outer(r,T)+outer(t,R)))*F(1,2)
    n=0
    for e in (1,-1):
        H=(4*k*F('2.0726')-1-gap)*outer(den,Den)+e*outer(A,B)
        P=cs(1,0,0)+e*cs(1,1,1)-8*k*(outer(c,C)+e*outer(s,S))
        X=cs(-1,1,0)+e*cs(-1,0,1)-8*k*(outer(s,C)+e*outer(c,S))
        W=a([H,P,X])
        d=math.lcm(*(w.denominator for w in W.flat))
        W=np.vectorize(lambda z:int(z*d),otypes=[object])(W)
        pieces,dep,exc=p.prove(W)
        assert exc==0
        n+=pieces
    return n
def profile(ds,ts,k,edge,gap,low):
    ds,ts,k,edge,gap,low=tuple(map(F,ds)),tuple(map(F,ts)),F(k),F(edge),F(gap),F(low)
    assert all(0<=d<=1 for d in ds)
    count=0
    for j,l,x,r in [(0,0,F(0),gap),(0,1,F(0),gap),(1,1,edge,gap),(1,1,F(0),-low)]:
        count+=check(j,l,x,r,ds,ts,k)
    print('PASS',edge,'leaves',count,'minimum mass',gap/(gap+low),flush=True)
def shoulders():
    ds=[1,1]
    ts=[0,F('.11')]
    k=F('.65')
    gap=F('.023')
    low=F('.275')
    cnt=check(0,0,F(0),gap,ds,ts,k,asym=True)
    cnt+=check(1,0,F('.6'),gap,ds,ts,k,identity=True,asym=True)
    cnt+=check(1,0,F(0),-low,ds,ts,k,asym=True)
    print('PASS shoulders leaves',cnt,'minimum mass',gap/(gap+low))
if __name__=='__main__':
    shoulders()
    profile(['.90','1'],['.049','.155'],'.618','13/16','.003','.66')
    profile(['.93','1'],['.07','.23'],'.62','1','.035','.94')
