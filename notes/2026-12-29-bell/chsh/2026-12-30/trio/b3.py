"""Two qutrits, threshold. Pure Python directed integer intervals, no transcendental calls."""
from math import isqrt
from fractions import Fraction as Q
assert __debug__
P=10**62
class I:
 def __init__(self,x=0,b=None):
    if b is not None:self.a,self.b=x,b
    elif isinstance(x,I):self.a,self.b=x.a,x.b
    else:
        z=Q(x)*P
        self.a,self.b=z//1,-((-z)//1)
    assert self.a<=self.b
 def __neg__(s):return I(-s.b,-s.a)
 def __add__(s,x):
    if isinstance(x,J):return NotImplemented
    x=I(x);return I(s.a+x.a,s.b+x.b)
 __radd__=__add__
 def __sub__(s,x):return s+(-x)
 def __rsub__(s,x):return -s+x
 def __mul__(s,x):
    if isinstance(x,J):return NotImplemented
    x=I(x);t=(s.a*x.a,s.a*x.b,s.b*x.a,s.b*x.b)
    return I(min(t)//P,-((-max(t))//P))
 __rmul__=__mul__
 def inv(s):
    assert s.a>0
    return I(P*P//s.b,-((-P*P)//s.a))
 def __truediv__(s,x):
    if isinstance(x,J):return NotImplemented
    return s*I(x).inv()
 def __rtruediv__(s,x):return x*s.inv()
 def sqrt(s):
    assert s.a>=0
    return I(isqrt(s.a*P),isqrt(s.b*P)+1)
 def __repr__(s):return str((s.a/P,s.b/P))
 def pos(s):return s.a>0
 def between(s,l,h):return (s-I(l)).pos() and (I(h)-s).pos()
def seg(a,b):return I(I(a).a,I(b).b)
class J:
 def __init__(s,x,d=0,h=0):
    if isinstance(x,J):s.x,s.d,s.h=x.x,x.d,x.h
    else:s.x,s.d,s.h=I(x),I(d),I(h)
 def __neg__(s):return J(-s.x,-s.d,-s.h)
 def __add__(s,t):
    t=J(t);return J(s.x+t.x,s.d+t.d,s.h+t.h)
 __radd__=__add__
 def __sub__(s,t):return s+(-t)
 def __rsub__(s,t):return -s+t
 def __mul__(s,t):
    t=J(t);return J(s.x*t.x,s.x*t.d+s.d*t.x,s.x*t.h+2*s.d*t.d+s.h*t.x)
 __rmul__=__mul__
 def inv(s):
    r=s.x.inv()
    return J(r,-r*r*s.d,2*r*r*r*s.d*s.d-r*r*s.h)
 def __truediv__(s,t):return s*J(t).inv()
 def __rtruediv__(s,t):return s.inv()*t
 def sqrt(s):
    r=s.x.sqrt();d=s.d/(2*r)
    return J(r,d,(s.h-2*d*d)/(2*r))
def rad(c):return (1-c*c).sqrt()
def ca(r,y):return (2-r*y)/(y-2*r)
def co(r,y):return (4-y-2*r)/(y-2*r)
def C(r,y):
 a=ca(r,y);b=co(r,y);s=rad(a);t=rad(b)
 return (1-r-r*r)*((2*a*a-1)*b-2*a*s*t)+(1+r)*rad(r)*(2*a*s*b+(2*a*a-1)*t)-a
rl=I('.75770711175952');rh=I('.75770711175953')
yl=I('2.02071485676204649');yh=I('2.02071485676204650')
R=seg(rl,rh);Y=seg(yl,yh)
r0=I('.757707111759526')
for y,sign in [(yl,-1),(yh,1)]:
 val=C(r0,y)+(R-r0)*C(J(R,1),y).d
 print('face sign',sign,val)
 assert (sign*val).pos()
for r,sign in [(rl,-1),(rh,1)]:
 val=C(J(r,1),Y).d
 print('derivative sign',sign,val)
 assert (sign*val).pos()
assert C(R,J(Y,1)).d.pos()
def certify(l,h,mode,j=0):
 t=seg(l,h)
 if j>24:raise AssertionError((l,h,mode))
 try:
    if mode=='C':val=C(t,Y)
    elif mode=='rr':val=C(J(t,1),Y).h
    else:raise ValueError
    if val.pos():return (1,j,val.a)
 except AssertionError:pass
 m=(l+h)/2
 a,b=certify(l,m,mode,j+1),certify(m,h,mode,j+1)
 return a[0]+b[0],max(a[1],b[1]),min(a[2],b[2])
for l,h,k in [(0,71,'C'),(71,81,'rr'),(81,95,'C')]:
 n,j,a=certify(Q(l,100),Q(h,100),k)
 print('global',l,h,k,n,j,'lower',a/P,flush=True)
f=I('.95')
assert ca(f,Y).between(0,'.70') and co(f,Y).between(0,'.70')
r,y=R,Y
A=ca(r,y);B=co(r,y);W=2*(2-r*r).sqrt();L=2*(y-2*r)
T=2*A/W
# No wrap of the angle at the stationary point. cos chi negative and cos(2 alpha+omega) positive.
assert (r+r*r-1).pos() and ((2*A*A-1)*B-2*A*rad(A)*rad(B)).pos()
assert A.between('.92','.94') and B.between('.91','.93') and T.between('.77','.79')
cp=(2-L*A/4)/(y-L/4);sp=L*rad(A)/(4*y-L)
cz=(W*T-L/2)/y;sz=W*rad(T)/y
cr=cp*A-sp*rad(A);sr=cp*rad(A)+sp*A
cm=cr*((1+B)/2).sqrt()-sr*((1-B)/2).sqrt()
sm=sr*((1+B)/2).sqrt()+cr*((1-B)/2).sqrt()
U=2*sz/sr;V=2*sz/rad(B)
a=U*(1-cr)+V*(1-B)/2
q=cz-a;H=sz/sm;h=U*V/(U+2*V);M=a+H*cm;b=H*(2-2*cm)-a
for name,x in [('cos phi',cp),('sin phi',sp),('cos z',cz),('sin z',sz),('cos rho',cr),('sin rho',sr),('cos m',cm),('sin m',sm),('U',U),('V',V),('a',a),('q',q),('H',H),('h',h),('M',M),('b',b)]:print(name,x)
assert cm.pos() and cr.pos() and sp.pos() and cz.pos() and b.pos() and q.pos()
assert (M-1-q-I('.29')).pos() and (H-h).between(0,'.048') and (H/h).between(1,'1.05')
for t in [H,h]:
 assert (U/2-t).pos() and (U-2*t+V-2*(U*U/4+t*t).sqrt()).pos()
 assert (-2*V+U*U*t*t/(2*(U/2-t)*(U/2-t)*(U/2-t))).pos()
# stationary point is the last (minimizing) one
j=((1+B)/2).sqrt()
p=(U*U/4+H*H-U*H*j).sqrt()
assert (-2*V+U*U*H*H/(2*p*p*p)).pos()
assert (I('.29')/2*(1-I('.19').sqrt())-I('.048')).pos()
print('PASS. Two-qutrit threshold 2.02071485676204649 < y < 2.02071485676204650')
