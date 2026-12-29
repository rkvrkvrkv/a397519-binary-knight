#!/usr/bin/env python3
"""Second arithmetic test, adapted from v4 audit directed.py. Directed intervals, derivative bounds and trivariate Bernstein interpolation."""
import json,sys
from pathlib import Path
from decimal import Decimal as D, getcontext, ROUND_FLOOR

if not __debug__:raise RuntimeError("Enable assertions")
path=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent/'witness.json'
raw=json.loads(path.read_text())
getcontext().prec=42
getcontext().rounding=ROUND_FLOOR

# Rounding towards -infinity. Every upper endpoint uses the identity
# ceil(a) = -floor(-a). Decimal.copy_negate changes only the sign.
neg=D.copy_negate
class Box:
    __slots__=('a','b')
    def __init__(self,a,b=None):
        self.a=a if type(a)==D else D(a)
        self.b=self.a if b is None else D(b)
        assert self.a<=self.b
    def __add__(x,y):
        if type(y)!=Box: y=Box(y)
        return Box(x.a+y.a,neg(neg(x.b)+neg(y.b)))
    __radd__=__add__
    def __neg__(x):return Box(neg(x.b),neg(x.a))
    def __sub__(x,y):return x+(-y)
    def __rsub__(x,y):return (-x)+y
    def __mul__(x,y):
        if type(y)!=Box:y=Box(y)
        l,h=x.a,x.b
        a,b=y.a,y.b
        if l>=0 and a>=0:return Box(l*a,neg(neg(h)*b))
        return Box(min(l*a,l*b,h*a,h*b),neg(min(neg(l)*a,neg(l)*b,neg(h)*a,neg(h)*b)))
    __rmul__=__mul__
    def inv(x):
        assert x.a>0
        return Box(D(1)/x.b,neg(D(-1)/x.a))
    def __truediv__(x,y):return x*(y if type(y)==Box else Box(y)).inv()
    def __rtruediv__(x,y):return x.inv()*y
    def sqrt(x):
        # Decimal.sqrt rounds to nearest even independently of context.
        assert x.a>0
        return Box(x.a.sqrt().next_minus(),x.b.sqrt().next_plus())

def hull(l):
    return Box(min(a.a for a in l),max(a.b for a in l))

def coeff(v):
    assert type(v)==int and 0<=v<10**14
    return Box(D(v).scaleb(-12))
def mag(x): return Box(0,max(x.b,neg(x.a)))
def high(x,y): return Box(max(x.a,y.a),max(x.b,y.b))
def trig(v):
    c=2/(1+v*v)-1
    return c,v*(1+c)
def require(*values):
    assert min(v.a for v in values)>0


from math import comb,factorial
from fractions import Fraction
from itertools import product
from functools import lru_cache
# All interval operations above follow the directed-decimal arithmetic
# of v3/joint_audit. Here use a different continuum test, interpolating
# the full polynomial Z at 45 points and checking Z^2 - g^2 in 3 variables.
def conv(a,b):
    c=[0]*(len(a)+len(b)-1)
    for j,u in enumerate(a):
        for k,v in enumerate(b):c[j+k]+=u*v
    return c

@lru_cache(None)
def lag(n,k):
    # Coefficients in u^i (1-u)^(n-i) of n! L_{nk}(u),
    # where L_{nk}(j/n) is the Kronecker delta.
    z=[(-1)**(n-k)*comb(n,k)]
    for j in range(n+1):
        if j!=k:z=conv(z,[-j,n-j])
    for j in range(n+1):
        assert sum(z[i]*j**i*(n-j)**(n-i) for i in range(n+1))==(j==k)*factorial(n)*n**n
    return z

def interpolate(d,w):
    degree=(4,2,2)[d]
    prev=range(degree+1)
    y=dict()
    for key in w:
        i=key[d];lo=hi=0
        for k in prev:
            L,H=w[key[:d]+(k,)+key[d+1:]]
            e=lag(degree,k)[i]
            lo+=e*(L if e>=0 else H)
            hi+=e*(H if e>=0 else L)
        y[key]=lo,hi
    return y
# Bisect in one direction by evaluating entries of ordinary triangular
# de Casteljau after restoring binomial scales. Here a[i] multiplies
# u^i*(1-u)^(n-i). We maintain those homogeneous scales upon splitting.
def split(v):
    n=len(v)-1
    a=[0]*(n+1)
    b=[0]*(n+1)
    for k,x in enumerate(v):
        # u = y /2. homogenized powers are y^k (2-y)^(n-k).
        for i in range(n-k+1):a[k+i]+=x*(2**(n-k-i))*comb(n-k,i)
        # u=(1+y)/2. homogenized powers (1+y)^k (1-y)^(n-k).
        for i in range(k+1):b[i]+=x*(2**i)*comb(k,i)
    return a,b
calls=maximum_depth=certified=physical=0
def positive2(B,depth=0):
    global calls,maximum_depth
    calls+=1
    maximum_depth=max(maximum_depth,depth)
    if all(min(r)>0 for r in B):return True
    if min(B[0][0],B[-1][-1],B[0][-1],B[-1][0])<=0:return False
    if depth>84:return False
    # transpose before splitting, alternating dimensions
    left,right=zip(*(split(r) for r in zip(*B)))
    return positive2(left,depth+1) and positive2(right,depth+1)
def layer(A,n,k):
    return positive2([[A.get((k,i,j),0) for j in range(n+1)] for i in range(n+1)])
scale=10**30
def floor(u):
    return (Fraction(u)*scale).__floor__()
def ceil(u):
    return (Fraction(u)*scale).__ceil__()
def full_radical(interval,first,Sx,Tx,cost2,extra):
    global certified,physical
    physical+=1
    m,r,C,D0,nu=first
    z=dict()
    for j in range(5):
        x=Box(interval.a)*(4-j)/4+Box(interval.b)*j/4
        a=Sx(j);h=Tx(j)
        W=(2*b-p*c*x*x+q*(x-1)+m2*(x*(stars[1][2]+stars[1][3])+2*r2-1)+cost2)/m
        for v,w in product(range(3),repeat=2):
            s,t=Box(v)/2,Box(w)/2
            C0=C*(s-a)-(D0-ell)*(t-h)
            Z=1+ r - W - x*(C*s+D0*t) - r*(s+t+s*t) +nu*(c*s*s+(1+R)*t*t)
            Z-=mt*(t-h)*(t-h)+my*(s*t-a*h)*(s*t-a*h)+x*M*C0*C0/(2*(q-qt))
            err=1-a*h if interval.a>=D('.894') else s*t-a*h
            Z-=plus*err*err+extra*(2-s*s-t*t)
            z[j,v,w]=floor(Z.a),ceil(Z.b)
    for j in (2,0,1):z=interpolate(j,z)
    z={k:u[0] for k,u in z.items()}
    if not all(layer(z,2,j) for j in range(5)):return False
    square={}
    for (i,j,k),a in z.items():
        for (l,v,w),h in z.items():
            ix=i+l,j+v,k+w
            square[ix]=square.get(ix,0)+a*h
    # g^2=(1-x^2)(1-s^2)(1-t^2). Bound 1-x^2 above
    # coefficientwise by using the lower bounds for nonnegative x.
    u,v=floor(interval.a),floor(interval.b)
    pX=conv([scale*scale-u*u,2*(scale*scale-u*v),scale*scale-v*v],[comb(6,j) for j in range(7)])
    pS=conv([1,2,0],[1,2,1])
    for (i,j,k) in square:
        square[i,j,k]-=pX[i]*pS[j]*pS[k]*(factorial(4)*factorial(2)**2)**2
    if not all(layer(square,4,j) for j in range(9)):return False
    certified+=1
    return True

assert raw['params']==[626523237785, 90868906918, 55277968116, 31614039076, 114093804418, 103138564598, 87534309763, 206176415014, 109707509007, 231041373254, 50485131300, 0]
p,b,m1,m2,r1,r2,z1,z2,v1,v2,n,n2=map(coeff,raw['params'])
M=m1+m2
E=m1*r1+m2*r2
q=1-p-M-E-m1*n
Q=Box(2).sqrt()
R=1/Q
c=1-R
require(p,b,m1,m2,r1,r2,q,q-M)
sign=lambda j,k:(-1)**(j*k)
for j in [0,1]:
    for k in [0,1]:
        a=sign(j,k)
        d=-sign(1-j,1-k)
        assert ((1 if j==k else -1)*a*d*(-1))==-1
        assert a*sign(j,k)==1 and d*sign(1-j,1-k)==-1
score=(Q-1)*b
stars=[]
for m,r,z,v,nu in [(m1,r1,z1,v1,n),(m2,r2,z2,v2,n2)]:
    C,S=trig(z)
    A,B=trig(v)
    require(C-S,A-B,S,B)
    score+=m*(A*C+B*S-1+r*(A+B-1)-2*nu*B*B)
    stars.append((m,r,C/Q,S/Q,nu))
score=2+2*score/(1+b)
assert D('2.07261202678387644')<score.a<=score.b<D('2.07261202678387645')
print("score",score.a,score.b,flush=True)
x0,u0,d=Box('.474'),Box('.852'),Box('.456')
epY,epT=Box('.0363'),Box('.037')
qt,ell=Box('.157'),Box('.122850')
L=2*b-(1-d)*E
B=2*(b-d*E)
T=1-u0*u0
A=p*c
Ap=p*c+M/2
for m,r,C,S,nu in stars:
    a=(1-r-r/d)/2-nu*R
    require(4*a-x0*x0)
    A-=m/(8*a)
    Ap-=m/(8*a-2*x0*x0)
require(A,Ap,B,q-L,2*(q-L)-q*x0,L+B*u0*u0-q)
loss1=A+q*T/2-q*q/(4*(q-L+B*T))
loss2=Ap+(q-L-q*x0)/(x0*x0)
loss=Box(min(loss1.a,loss2.a))
mix=x0*x0/(1/loss+1/(p*R))-m1*n*(2+2*R)
D1=L+B*(2*u0*u0-1)-q*(1-x0*x0).sqrt()
D2=2*b*(1+u0*u0)-E-q*(1-x0*x0).sqrt()
CT=m1*n*R*(1+1/epT)/2
CY=m1*n*(1+1/epY)
chi=Box('.950')
alphaT=R*(1+1/epT);alphaY=1+1/epY
require(loss,D1,D2-CY/2,b-CY)
require(q-qt-M,stars[0][3]-ell,qt*x0-m1*ell,R*Box('.2209')-Box('.395')*Box('.395'))
baseT=2*n*R*(1+epT)
mt=baseT+Box('.00067')
mu=2*n*(1+epY)
theta=Box('.066')
my=mu*(1-theta)
plus=5*theta*mu/2
lam=mu*theta*(1+1/(1-4*theta))
paid=12*theta*m1*mu
require(1-12*theta,D2-CY/2-4*paid,b-CY-2*paid)
# A different check: scale the second error by a fixed positive
# factor and certify strict diagonal dominance by rows.
a1=Box('.03138')
a2=(1-x0)/2
h=(1+x0)/(2*x0.sqrt())
v=a2/x0.sqrt()
penalty=4*b-m1*baseT
require(penalty)
def response(a,d):
    return (m1*a1*(a1*a+ell*a2*d)/(4*penalty)
             +m1*ell*ell*(h*(h*a+v*d)/(8*p*R)+a2*(d+(1+x0)*a2*a/2)/(2*qt*x0)),
            m1*ell*a2*(a1*a+ell*a2*d)/(4*penalty)
             +m1*ell*ell*(v*(h*a+v*d)/(8*p*R)+(d+a2*a)/(2*qt*x0)))
scale2=Box('.025')
left,right=response(Box(1),scale2)
require(mt-baseT-left,mt*scale2-right)
print('weighted diagonal dominance margins',(mt-baseT-left).a,(mt*scale2-right).a)
print('small coefficient',loss.a,'central slack',(D2-CY/2-4*paid).a,'mu',mt.b,my.b)
rows=[list(map(coeff,row)) for row in raw['grid']]
assert rows[0][0].a==x0.a and rows[-1][0].b==1
for k in ('.60','.894','.84','.848','.950'):
    assert any(g[0].a==D(k) for g in rows)
base0=next(g for g in rows if g[0].a==D('.848'))
for r in rows:
    assert len(r)==7
    require(*r)
    assert all(e.b<=1 for e in r[1:5])
    for i in (1,3):
        if r[0].a<=D('.848'):r.append(r[i])
        elif r[0].a>=chi.a:r.append(Box(1))
        else:
            z=(r[0]-base0[0])/(chi-base0[0])
            u=1-z
            r.append(base0[i]+z*(1-base0[i])*(1+Box('.026')*u*u*u*u+Box('.15')*z*u))
    if r[0].a<D('.6'):
        r[7]+=Box('.25')*(Box('.6')-r[0])/Box('.126')
    require(r[7],r[8])
    assert max(r[7].b,r[8].b)<=1
for row in rows:require(a1-mag(2*baseT*row[8]-ell*row[0]))
count=depth=0
worst=D(-1)
detmin=D(1)
lip=D(0)
for a,b0 in zip(rows,rows[1:]):
    l,u=a[0],b0[0]
    require(u-l)
    derivative=[(q1-q0)/(u-l) for q0,q1 in zip(a,b0)]
    def param(x,i):
        def point(w):return a[i]+(w-l)*derivative[i]
        return hull([point(Box(x.a)),point(Box(x.b))])
    Yp=derivative[7]*hull([a[8],b0[8]])+derivative[8]*hull([a[7],b0[7]])
    scaleG=l/(1-l*l).sqrt()+Box('.395')
    lip=max(lip,((alphaT*derivative[8]*derivative[8]+alphaY*mag(Yp)*mag(Yp))*Box('1.2209')/scaleG/scaleG).b)
    if l.a>=D('.84'):
        assert all(h[i].a==h[i].b==1 for i in (2,4) for h in (a,b0))
    else:
        for i,j in ([(3,8)] if l.a<D('.6') else [(1,7),(3,8)]):
            assert all(h[i].a==h[j].a==h[i].b==h[j].b for h in (a,b0))
    def check(interval):
        xm=Box((interval.a+interval.b)/2)
        base=2*b-p*c*xm*xm+q*(xm-1)
        slope=q-2*p*c*interval
        mixed=Box(0)
        pure=Box(0)
        smallest=D(1)
        for i,(m,r,C,S,nu) in enumerate(stars):
            def pars(x):
                s,t,H=[param(x,j+i) for j in [1,3,5]]
                k1=(1-x*x)/H
                k2=S*x+2*(r-(1+R)*nu)
                return s,t,H,high(k1,k2),k1,k2
            s,t,H,K,_,_=pars(xm)
            base+=m*(xm*(C*s+S*t)+r*((1+s)*(1+t)-2)-1+
                     ((1-s*s)*H+(1-t*t)*K)/2-nu*(c*s*s+(1+R)*t*t))
            x=interval
            s,t,H,K,k1,k2=pars(x)
            ds,dt,dH=[derivative[i+j] for j in [1,3,5]]
            dk1=-(2*x+k1*dH)/H
            dK=dk1 if k1.a>k2.b else S if k2.a>k1.b else hull([dk1,S])
            slope+=m*(C*(s+x*ds)+S*(t+x*dt)+r*((1+s)*dt+(1+t)*ds)
                      +(dH*(1-s*s)+dK*(1-t*t))/2-H*s*ds-K*t*dt
                      -2*nu*(c*s*ds+(1+R)*t*dt))
            gs=x*C+r*(1+t)-s*(H+2*nu*c)
            gt=x*S+r*(1+s)-t*(K+2*nu*(1+R))
            mixed+=m*r*Box(max(D(0),(2*d-s-t).b))
            def triple(U,V,B,pen1=0,pen2=0,pen3=0):
                aa=H+2*nu*c-U*U*B-pen1
                ab=-r+U*V*B
                dd=K+2*nu*(1+R)-V*V*B-pen2
                return aa,mag(ab)+pen3,dd
            tests=[triple(C,S,M*x/q,r/d,r/d)]
            drift=M*x/(q-qt)
            if i==1:tests.append(triple(C,S,drift))
            else:
                ss,tt=param(x,7),param(x,8)
                bt=r+x*ell-2*mt*tt
                by=r-2*my*ss*tt
                C1=C
                S1=S-ell
                vs=r-mag(by)-2*lam
                sur=my+plus*(1-ss*tt)
                vt=bt-mag(by)
                low1=C1*(x-drift)+vs-2*(sur-nu*(1+R))
                low2=S1*(x-drift)+vt-2*(sur-mt-nu*c)
                if min(vs.a,vt.a,(by+my).a,low1.a)<0:return None
                if interval.a<D('.84') and low2.a<0:return None
                extra=Box(max(D(0),(-low2/2).b))
                if interval.a<D('.84'):
                    fee=my+plus
                    if interval.a<D('.6'):
                        diff=mag(ss-s)*t
                        pure+=m*fee*6*diff*diff
                        fee=fee*6/5
                    tests.append(triple(C1,S1,drift,2*fee*t*t,2*(mt+fee),2*fee*t))
            for j,(a1,b1,d1) in enumerate(tests):
                if a1.a<=0:return None
                f=d1-b1*b1/a1
                if f.a<=0:return None
                smallest=min(smallest,(a1*f).a)
                shift=mag(gt)+b1*mag(gs)/a1
                cost=m*(mag(gs)*mag(gs)/a1+shift*shift/f)/2
                if j==0:mixed+=cost
                else:pure+=cost
        common=base+(interval-xm)*slope
        top=(common+mixed).b
        top=max(top,(common+mixed+m1*n*(2+2*R)-x*x/(1/loss+1/(p*R))).b)
        if top>=0:return None
        if x.a<D('.84'):
            top=max(top,(common+pure).b)
            if top>=0:return None
        else:
            def at(j,k):
                y=(Box(interval.a)*(4-j)+Box(interval.b)*j)/4
                return param(y,k)
            if not full_radical(interval,stars[0],lambda j:at(j,7),lambda j:at(j,8),pure,extra):return None
        return top,smallest
    todo=[(l.a,u.b,0)]
    while todo:
        la,lb,j=todo.pop()
        val=check(Box(la,lb))
        if val is None:
            assert j<22,(la,lb,j)
            y1,y2=(2*la+lb)/3,(la+2*lb)/3
            assert la<y1<y2<lb
            todo.extend([(la,y1,j+1),(y1,y2,j+1),(y2,lb,j+1)])
        else:
            count+=1
            worst=max(worst,val[0])
            detmin=min(detmin,val[1])
            depth=max(depth,j)
flag=p-m1*n*Box(lip)
require(flag)
print('Lipschitz upper, flag margin',lip,flag.a)
print("grid, ternary leaves, depth, worst non-radical bound, min det:",len(rows),count,depth,worst,detmin)
print('trivariate cells:',certified,'of',physical,'attempts; bivariate coefficient tests:',calls,'peak depth',maximum_depth)

