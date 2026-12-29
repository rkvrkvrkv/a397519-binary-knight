"""Independent rational checks on the scalar estimates, univariate basis and
placement of tensor factors. Run python3 cross.py. Does not re-run the
Bernstein subdivision in verify.py."""
from fractions import Fraction as F
from math import comb
from functools import lru_cache
import verify as v
import mass as m
if not __debug__:raise RuntimeError('enable asserts')
tl,tu=map(F,['2.82842712474619009760','2.82842712474619009761'])
assert tl*tl<8<tu*tu
low=F('2.07261202678387644');k=F('.66158060')
kmin=1/(2*(tu-low))
assert kmin>F('.6615374')
assert kmin-F('1.87110')/tl>F('.30')*F('.000012')
assert 1-F('1.318')*(tu-low)>F('.0038')
assert 1-1/(tl*kmin)>F('.46540')
assert (low-1/(2*F('.584')))/tu>F('.43')
for beta,target in [('2.07304','.4307'),('2.148','.4654006')]:
    beta=F(beta)
    slope=(F('.5')-k*(tu-beta))/(beta-low)
    assert (low-1/(2*slope))/tu>F(target)
for cut,eta in [('.544','.43'),('.596','.4654')]:
    r=F(cut)/F('2.4142')
    assert 2*r/(1+r*r)<F(eta)
assert F('.9999')<F('2.4142')*(tl/2-1)<F('2.4142')*(tu/2-1)<1
print('scalar checks pass')
def bern(c,x):
    c=[F(z,10**6) for z in c]
    while len(c)>1:c=[a*(1-x)+b*x for a,b in zip(c,c[1:])]
    return c[0]
def direct(x):
    z=x/F('2.4142')
    c,s=(1-z*z)/(1+z*z),2*z/(1+z*z)
    params=[bern(row,x) for row in v.params]
    den=2*12071*10**6*(12071**2+(5000*x)**2)*(5000*x)**2
    for p in params:den*=10**12*(1+p*p)
    a,b=bern(v.alpha,x),bern(v.radius,x)
    out=[1,c,s,(a-b)*c,a*c*c/s+b*s,b/(1-c)]
    for p,q in zip(params[:2],params[2:]):
        M=(1-p*p)/(1+p*p);N=(1-q*q)/(1+q*q)
        out.extend([M,N,M*N,4*p*q/(1+p*p)/(1+q*q)])
    return [den*z for z in out]
def poly(q,x):
    a=x.numerator;b=x.denominator
    return F(sum(z*a**i*(b-a)**(len(q)-1-i) for i,z in enumerate(q)),b**(len(q)-1))
XX=v.lift(False)
allcols=XX[:6]+[z for block in XX[6] for z in block]
assert all(len(q)==58 for q in allcols)
for i in range(1,59):
    x=F(i,58)
    assert [poly(q,x) for q in allcols]==direct(x)
print('all 14 degree-57 univariate numerators verified at 58 nodes')
for degree in [1,57,114]:
    for num,den in [(1,2),(149,250),(101,250),(1,10000),(9999,10000)]:
        M=v.left(degree,num,den)
        x=F(2,5)
        for j in range(degree+1):
            y=x*F(num,den)
            assert poly(M[:,j],x)==den**degree*y**j*(1-y)**(degree-j)
print('all columns of all Bernstein splits pass')
def test(center,l,x,y):
    lowx=x<=F('.596');lowy=y<=F('.596')
    I,P,T=v.parts(center,l,lowx,lowy)
    def vals(z):
        data=direct(z) if z else [1,1,0,0,0,0]+[1,1,1,0]*2
        return [F(t,data[0]) for t in data],data[0]
    X,dx=vals(x);Y,dy=vals(y)
    def evaluate(parts):
        return sum(k*poly(a,x)*poly(b,y) for k,a,b in parts)/(dx*dy*2*10**6)
    H,Z,V=map(evaluate,[I,P,T])
    _,a,b=X[:3];_,c,d=Y[:3]
    U=[0,a*(c if l==1 else d),b*(d if l==1 else c)]
    M=[0,0,0]
    for j in [6,10]:
        A,B,C,D=X[j:j+4];E,G,J,K=Y[j:j+4]
        M[0]+=(1+D*K+l*C*J)/8
        M[1]+=(A+B)*(E+l*G)/16
        M[2]+=(A-B)*(E-l*G)/16
    M[0]+=F('.871097')
    for i in [1,2]:M[i]-=F('1.87110')*U[i]
    for p,q,xp,yp in [(x,y,X,Y),(y,x,Y,X)]:
        if not p:continue
        ct,st=xp[1:3]
        f,g=yp[1:3] if l==1 else yp[2:0:-1]
        mp=F('.4654')-f if q<=F('.596') and l<0 else 0
        mn=F('.4654')+f
        aa,rr=bern(v.alpha,p),bern(v.radius,p)
        j=1 if l==1 or p==x else 2
        M[0]+=rr*(mp+mn)/2/(1-ct)
        M[j]+=aa*ct*f+rr*((mp-mn)/2/(1-ct)-U[j])
        M[3-j]-=aa*ct**2*g/st+rr*U[3-j]
    assert [H,Z,V]==M
for x in map(F,['0','.18','.92']):
    for y in map(F,['.49','.82']):
        for l in [1,-1]:test(x==0,l,x,y)
print('direct rational sector triples pass at 12 test points')
