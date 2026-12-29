#!/usr/bin/env python3
"""Second arithmetic test, adapted from v4 audit directed.py. Directed intervals, derivative bounds and trivariate Bernstein interpolation."""
import json,sys
from pathlib import Path
from decimal import Decimal as D, getcontext, ROUND_FLOOR

if not __debug__:raise RuntimeError("Enable assertions")
path=Path(sys.argv[1]) if len(sys.argv)>1 else Path(__file__).resolve().parent/'tuned.json'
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

            Z=1+ r - W - x*(C*s+D0*t) - r*(s+t+s*t) +nu*(c*s*s+(1+R)*t*t)
            Z-=mt*(t-h)*(t-h)+my*(s*t-a)*(s*t-a)
            err=1-a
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

assert raw['params']==[619585359250,90356232819,62386135069,31751218245,129987597051,105113780268,82911130573,214231363371,104232336746,238595096550,72015885741,0]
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
assert D('2.07263711522814210')<score.a<=score.b<D('2.07263711522814211')
print("score",score.a,score.b,flush=True)
cap=1-2*(score-2)/(c*(2*Q-score))
assert cap.b<D('.34373669717671')
print('budget',cap.a,cap.b)
for j in range(1100):
    x=Box(j,j+1)/2000
    g=(1-x*x).sqrt()
    f=2*b-p*c*x*x+q*(x-1)
    for m,r,C,S,nu in stars:
        H=g-2*nu*R
        A=x*C+r
        B=x*S+r
        require(H-r)
        f+=m*(g-1-r+(A+B)*(A+B)/(4*(H-r))+(A-B)*(A-B)/(4*(H+r)))
    require(-f)
theta=Box('.207')
mu=2*n;mt=2*n*R;eta=Box('.81')
reserve=q-m1*stars[0][2]*eta/(1-eta)
require(reserve,2*mt*reserve-m1*stars[0][3]*stars[0][3])
rows=[list(map(coeff,row)) for row in raw['grid']]
assert rows[0][0].a==D('.55') and rows[-1][0].a==1
assert any(row[0].a==D('.83') for row in rows)
def pair(x):
    delta=2*mu*(1-theta+R)-2*r1-x*stars[0][3]+Box('.000005')
    d=delta/2/(mt+mu*(1-theta)*(1-2*theta))
    return (1-d*(1-2*theta),1-d)
points=[[Box(c) for c in a.split()[:3]] for a in """0.83 .476025 .559993
.834 .48999 .569937
.838 .50502 .580867
.846 .536266 .601007
.87 .627801 .666127
.872 .6418155 .6608052
.874 .6490012 .6626909
.876 .6593286 .6632649
.878 .6703045 .6634694
.880 .6815454 .6639034
.882 .6929532 .6647256
.884 .7046161 .6658365
.886 .7159631 .6679942
.888 .7279784 .6697745
.890 .7401927 .6719873
.892 .7464401 .6820601
.894 .7507177 .6947156
.896 .7551291 .7073690
.898 .7652794 .7124628
.900 .7760035 .7171978
.902 .7857805 .7233184
.904 .7965047 .7285340
.906 .8071100 .7343111
.908 .8178423 .7403308
.910 .8285655 .7467684
.912 .8390058 .7539475
.914 .8495337 .7614030
.916 .8594918 .7697698
.918 .864 .78
.922 .877 .798""".splitlines()]
points.append([Box('.926'),*pair(Box('.926'))])
for row in rows:
    x=row[0]
    require(*row)
    assert max(col.b for col in row[1:5])<=1
    if x.a<D('.83'):row.extend([row[1]*row[3],row[3]])
    elif x.a>=D('.926'):row.extend(pair(x))
    else:
        left,right=next((a,b) for a,b in zip(points,points[1:]) if a[0].a<=x.a<b[0].a)
        t=(x-left[0])/(right[0]-left[0])
        row.extend(t*b+(1-t)*a for a,b in zip(left[1:],right[1:]))
    assert all(0<=h.a<=h.b<=1 for h in row[7:])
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
    if l.a>=D('.83'):
        assert all(h[i].a==h[i].b==1 for i in (2,4) for h in (a,b0))
    def check(interval):
        xm=Box((interval.a+interval.b)/2)
        base=2*b-p*c*xm*xm+q*(xm-1)
        slope=q-2*p*c*interval
        global my,plus
        exact=interval.a>=D('.83')
        th=(theta if interval.a>=D('.914') else Box(0) if interval.a<D('.873') else 5*(xm-Box('.873')))
        assert 0<=th.a<=th.b<D('.25')
        my=mu*(1-th)
        plus=mu*th*2*(1-th)/(1-2*th)
        lam=mu*th*(1+1/(1-4*th))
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
            if i==1:tests=[(H,r,K)]
            else:
                ss,tt=(param(x,7),param(x,8)) if exact else (s*t,t)
                Y=r-2*my*ss
                A=r+eta*C*x-2*lam-mag(Y)
                B=r+x*S-2*mt*tt-mag(Y)
                P=my+plus*(1-ss)
                if min(A.a,(Y+my).a,(A-2*(P-nu*(1+R))).a)<0:return None
                if exact:
                    for end in [x.a,x.b]:
                        if (r+Box(end)*S-2*mt*param(Box(end),8)-mag(r-2*my*param(Box(end),7))).a<0:return None
                elif B.a<0:return None
                extra=Box(max(D(0),(P-mt-nu*c-B/2).b))
                if not exact and extra.a>0:return None
                tests=[] if exact else [(H+2*nu*c-2*my*t*t,r+2*my*t,K+2*nu*(1+R)-2*(mt+my))]
            for j,(a1,b1,d1) in enumerate(tests):
                if a1.a<=0:return None
                f=d1-b1*b1/a1
                if f.a<=0:return None
                smallest=min(smallest,(a1*f).a)
                shift=mag(gt)+b1*mag(gs)/a1
                cost=m*(mag(gs)*mag(gs)/a1+shift*shift/f)/2
                pure+=cost
        top=D(-1)
        if not exact:
            top=(base+(interval-xm)*slope+pure).b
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
print("grid, ternary leaves, depth, worst non-radical bound, min det:",len(rows),count,depth,worst,detmin)
print('trivariate cells:',certified,'of',physical,'attempts; bivariate coefficient tests:',calls,'peak depth',maximum_depth)

