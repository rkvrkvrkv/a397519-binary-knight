"""Cross check of the extension with a different algebraic function and backend.
mpmath.iv over real intervals, no use of angle.py, b3.py or a trigonometric library.
All decimal starting points are strings. Do not run with -O.
"""
from mpmath import iv
from fractions import Fraction as Q
import mpmath
assert __debug__
iv.dps=48
def I(x):
 if type(x)==Q:return iv.mpf(x.numerator)/x.denominator
 return iv.mpf(x)
def seg(a,b):return iv.mpf([I(a).a,I(b).b])
def C(r,y,s=0):
 # b^3 C of K7I, with directional derivative along (1,s)
 t=1-r;u=y-2;b=2*t+u;v=1-r*r
 A=2-r*y;B=2*t-u;S=iv.sqrt(v*u*(4+u));T=iv.sqrt(8*t*u)
 X=1-r-r*r;Y=(1+r)*iv.sqrt(v)
 E=A*A-S*S;F=2*A*S
 W=E*B-F*T;V=E*T+F*B
 da=-y-r*s;db=-2-s;ds=(-r*u*(4+u)+s*v*y)/S;dt=4*(s*t-u)/T
 dx=-1-2*r;dy=iv.sqrt(v)-r*(1+r)/iv.sqrt(v)
 de=2*(A*da-S*ds);df=2*(A*ds+S*da)
 dw=de*B+E*db-df*T-F*dt;dv=de*T+E*dt+df*B+F*db
 return X*W+Y*V-A*b*b,dx*W+X*dw+dy*V+Y*dv-da*b*b-2*A*b*(s-2)
a=I('.732');s=I('.00798');lo=I('2.020609321969734');hi=I('2.020609321969735')
assert C(a,lo)[0]<0<C(a,hi)[0]
ya=seg(lo,hi)
def exterior(l,h,d=0):
 r=seg(l,h); y=ya+s*(r-a)
 assert y>2 and y<I('2.02072')
 val,der=C(r,y,s)
 if val>0:return 1,0,d
 if h<Q(".732") and der<0 and C(I(h),ya+s*(I(h)-a))[0]>0:return 1,0,d
 if d>=3 and h<Q(".732"):
  m=I((l+h)/2)
  if C(m,ya+s*(m-a))[0]+(r-m)*der>0:return 1,0,d
 if h==Q('.732') and der<0:
  print('endpoint derivative',der,'cell starts',l)
  return 0,1,d
 assert d<33
 m=(l+h)/2
 p,q,j=exterior(l,m,d+1);x,y,k=exterior(m,h,d+1)
 return p+x,q+y,max(j,k)
print('mpmath',mpmath.__version__,'decimal precision',iv.dps)
print('left exterior positive leaves / monotone terminal leaf / depth',exterior(Q(0),Q('.732')))
assert C(a,ya,s)[1]<0 and s*1004>8
# sign check of C_r + 4G/(1+2G) C_y at graph points
for g,l,h in [('0.002','.73205523778507','.73205523778508'),('0.0005','.75167305472544','.75167305472545')]:
 G=I(g);p=4*G/(1+2*G)
 for rr,sg in [(l,-1),(h,1)]:
  r=I(rr);i=Q('2.02050');j=Q('2.02080')
  assert C(r,I(i))[0]<0<C(r,I(j))[0]
  for _ in range(90):
   m=(i+j)/2;f=C(r,I(m))[0]
   if f>0:j=m
   else:
    assert f<0
    i=m
  Y=seg(i,j)
  assert sg*C(r,Y,p)[1]>0
  b=(1+2*G)*Y-4*G*r
  print('G',g,'r',rr,'stationarity',C(r,Y,p)[1],'score',b)
print('PASS: exterior and both maximizer brackets from scaled cosine residual.')

