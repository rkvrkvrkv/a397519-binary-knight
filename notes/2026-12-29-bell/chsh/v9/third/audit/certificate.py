"""Rigorous check for the off-central affine bound.
Pure Python with outward rational intervals. No arbitrary-precision library required.
"""
from functools import lru_cache
from math import isqrt
from collections import Counter
import sys
if not __debug__: raise RuntimeError('Run without -O')
S=10**22
class I:
    __slots__=('l','h')
    def __init__(self,l,h=None):
        self.l=l; self.h=l if h is None else h
        assert self.l<=self.h
    def __add__(a,b):
        if not isinstance(b,I):return NotImplemented
        return I(a.l+b.l,a.h+b.h)
    def __neg__(a):return I(-a.h,-a.l)
    def __sub__(a,b):return a+-b
    def __mul__(a,b):
        if not isinstance(b,I):return NotImplemented
        L=(a.l*b.l,a.l*b.h,a.h*b.l,a.h*b.h)
        return I(min(L)//S,-((-max(L))//S))
    def inv(a):
        if a.l<=0:raise ValueError('denominator')
        return I(S*S//a.h,-((-S*S)//a.l))
    def __truediv__(a,b):return a*b.inv()
    def sqrt(a):
        if a.l<=0:raise ValueError('square root')
        return I(isqrt(a.l*S),isqrt(a.h*S)+1)
def rat(n,d=1):return I(n*S//d,-((-n*S)//d))
zero=I(0);one=I(S);two=I(2*S);half=rat(1,2)
R=one/two.sqrt();c=one-R;x=two/(one+(one+rat(4)*c).sqrt());lam=two;J=two*lam-x
class Jet:
    __slots__=('v','d','dd')
    def __init__(self,v,d=zero,dd=zero):
        self.v=v;self.d=d;self.dd=dd
    def __add__(a,b):
        if isinstance(b,I):return Jet(a.v+b,a.d,a.dd)
        return Jet(a.v+b.v,a.d+b.d,a.dd+b.dd)
    __radd__=__add__
    def __neg__(a):return Jet(-a.v,-a.d,-a.dd)
    def __sub__(a,b):return a+-b
    def __rsub__(a,b):return -a+b
    def __mul__(a,b):
        if isinstance(b,I):return Jet(a.v*b,a.d*b,a.dd*b)
        return Jet(a.v*b.v,a.d*b.v+a.v*b.d,a.dd*b.v+two*a.d*b.d+a.v*b.dd)
    __rmul__=__mul__
    def inv(a):
        h=a.v.inv()
        return Jet(h,-a.d*h*h,(two*a.d*a.d*h-a.dd)*h*h)
    def sqrt(a):
        h=a.v.sqrt();r=half/h;d=a.d*r
        return Jet(h,d,(a.dd-two*d*d)*r)
@lru_cache(None)
def data(a,b):
    # t = tan(angle/2), z = sin(2*angle)
    t=Jet(I(a,b),one)
    g=(one+t*t).inv()
    C=(one-t*t)*g; A=two*t*g
    z=two*C*A; u=z*z
    s=x+u*(rat(-194,1000)+u*(rat(-144,1000)+u*(rat(1207,1000)+u*(rat(-247,1000)+u*rat(-458,1000)))))
    d=z*(lam/(one+x)+u*(rat(168,1000)+u*(rat(-595,1000)+u*(rat(474,1000)+u*(rat(-449,1000)+u*rat(270,1000))))))
    y=s*d
    if max(s.v.h,d.v.h)>=S or min(s.v.l,d.v.l)<0:raise ValueError('split')
    h=((one-s*s)*(one-d*d)).sqrt()
    return s,d,y,h,C,A
signs=(one,-one)
@lru_cache(None)
def arm(a,b,idx):
    s,d,y,h,C,A=data(a,b);e=signs[idx]
    return J+s+e*(d+y)-two*lam*(C+e*A)
# F=H^2-Z^2-X^2 is evaluated by deriving H,Z,X separately in
# tensor-product form. Given two tuples of jets, a term is (weight,i,j).
terms=[]
for e in signs:
    terms.append(( ((one,3,3),(e,2,2)),
              ((R,0,0),(R*e,1,1),(-two*lam,4,4),(-two*lam*e,5,5)),
              ((R,1,0),(R*e,0,1),(-two*lam,5,4),(-two*lam*e,4,5)) ))
def square_value(U,V,k):
    total=zero
    for direction,w in enumerate(terms[k]):
        a=J if direction==0 else zero
        for z,i,j in w:a=a+z*U[i].v*V[j].v
        total=(total+a*a) if direction==0 else (total-a*a)
    return total
@lru_cache(None)
def point(a,b,k):
    if a==0 and b==0:return zero
    return square_value(data(a,a),data(b,b),k)
def hessian(U,V,k,needxy):
    # one-half of the Hessian
    xx=yy=xy=zero
    for direction,w in enumerate(terms[k]):
        a=J if direction==0 else zero
        ax=ay=axx=ayy=axy=zero
        for z,i,j in w:
            p=U[i];r=V[j]
            f=z*p.v; g=z*r.v
            a=a+f*r.v
            ax=ax+g*p.d;ay=ay+f*r.d
            axx=axx+g*p.dd;ayy=ayy+f*r.dd
            if needxy:axy=axy+z*p.d*r.d
        sg=one if direction==0 else -one
        xx=xx+sg*(ax*ax+a*axx)
        yy=yy+sg*(ay*ay+a*ayy)
        if needxy:xy=xy+sg*(ax*ay+a*axy)
    return xx,yy,xy
def pairtest(a,b,c,d,k):
    U,V=data(a,b),data(c,d)
    f=square_value(U,V,k)
    if f.l>0:return 'range'
    assert f.h>=0,(a,b,c,d,k,f.h)
    orig=a==c==0
    xx,yy,xy=hessian(U,V,k,orig)
    if orig:
        if min(xx.l,yy.l)+min(xy.l,0)>0:return 'origin'
        return None
    low=min(point(i,j,k).l for i in [a,b] for j in [c,d])
    assert low>0,(a,b,c,d,k,low)
    if 4*S*S*low>max(0,xx.h)*(b-a)**2+max(0,yy.h)*(d-c)**2:return 'chord'
    return None
def armtest(a,b,k):
    f=arm(a,b,k)
    if f.v.l>0:return 'range'
    assert f.v.h>=0,(a,b,k)
    if a==0:
        if f.dd.l>0:return 'origin'
        return None
    low=min(arm(i,i,k).v.l for i in [a,b])
    assert low>0,(a,b,k)
    if 8*S*S*low>max(0,f.dd.h)*(b-a)**2:return 'chord'
    return None
def check(mode,k):
    end=4143*S//10000
    assert (S+end)**2>2*S*S
    pending=[(0,end,0,end,0)];stats=Counter();depth=0
    while pending:
        a,b,c,d,n=pending.pop()
        assert n<=30,(a,b,c,d,n)
        depth=max(depth,n)
        try:
            if mode=='arm':ok=armtest(a,b,k)
            else:ok=pairtest(a,b,c,d,k)
        except ValueError:ok=None
        if ok:stats[ok]+=1;continue
        X=(a+b)//2;Y=(c+d)//2
        if mode=='arm':
            pending.extend([(a,X,0,0,n+1),(X,b,0,0,n+1)])
        else:
            for aa,bb in [(a,X),(X,b)]:
                for cc,dd in [(c,Y),(Y,d)]:
                    if aa<cc:continue # F symmetric. Y and X use the same midpoint rule.
                    pending.append((aa,bb,cc,dd,n+1))
    print(mode,('plus','minus')[k],'leaves',sum(stats.values()),'depth',depth,dict(stats),flush=True)
if __name__=='__main__':
    print('integer scale',S,' x interval',x.l,x.h,flush=True)
    for mode in ('arm','pair'):
        for k in range(2):check(mode,k)
    print('Off-center certificate verified.')
