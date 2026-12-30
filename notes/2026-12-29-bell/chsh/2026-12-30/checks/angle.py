"""Independent dyadic enclosure via angular derivatives. No imports from K7I."""
from dyadic import *
# H = 2 alpha + omega + theta - chi. t=1-r; u=y-2.
# Return H_r, H_y. Directional derivatives from logarithmic derivatives of factors.
def grad(r,y,dir=None):
 t=1-r;u=y-2;v=t*(1+r);w=1+v;b=2*t+u;c=u*(4+u);d=b*b+c
 f=sq(v);z=sq(c);l=sq(d)
 n=c-r*(2*t*t+u*(1+r*r))
 A=2*n/(w*b*l);D=2*z/b;E=sq(2*u*(1+r))/b;F=(2-r)*(1+r)/w
 R=(A+D+E-F)/f
 G=2*f/(b*l);I=4*f/(b*z);J=sq(2*t/u)/b
 Y=G+I+J
 if dir is None:return R,Y
 # differentiate along (1,dir), keeping dir constant
 a=dir;bb=(a-2)/b;cc=(4+2*u)*a/(2*c);dd=(b*(a-2)+(2+u)*a)/d
 vv=-r/v;ww=-2*r/w
 nn=(4+2*u)*a-2*t*t+4*t*r-u*(1+3*r*r)-a*r*(1+r*r)
 dR=((2*nn/(w*b*l)-A*(ww+bb+dd))+D*(cc-bb)+E*((a/u+1/(1+r))/2-bb)-F*(-1/(2-r)+1/(1+r)-ww))/f-R*vv
 dY=G*(vv-bb-dd)+I*(vv-bb-cc)+J*((-1/t-a/u)/2-bb)
 return dR,dY
def sign(r,y):
 # sign H near contact, using the sine of theta-(chi-2 alpha-omega).
 t=1-r;u=y-2;b=2*t+u;c=u*(4+u);v=t*(1+r)
 ca=2-r*y;sa=sq(v*c);co=2*t-u;so=sq(8*t*u)
 ct=ca;st=sq(v*(b*b+c));ch=1-r-r*r;sh=(1+r)*sq(v)
 co2=(ca*ca-sa*sa)*co-2*ca*sa*so
 si2=2*ca*sa*co+(ca*ca-sa*sa)*so
 assert co2>0 and si2>0 and ch<0 and ca>0 and co>0
 return st*(ch*co2+sh*si2)-ct*(sh*co2-ch*si2)
def split(fn,a,b,n=0):
 assert n<32,(a,b)
 x=interval(a,b)
 if fn(x):return (1,n)
 m=(a+b)/2
 p,i=split(fn,a,m,n+1);q,j=split(fn,m,b,n+1)
 return p+q,max(i,j)
rl='0.75770711175952600678049';rh='0.75770711175952600678050'
yl='2.02071485676204649071930926993';yh='2.02071485676204649071930926995'
r=interval(rl,rh);y=interval(yl,yh)
# signs of H_r on vertical walls and H on horizontal walls.
assert grad(B(rl),y)[0]<0 and grad(B(rh),y)[0]>0
# At y faces use |H(r)-H(mid)| <= |dr| sup|H_r|. sin 1-Lipschitz.
# sign() returns sin H times b^4*(2-r^2) < 2 here.
for yy,sg in [(B(yl),-1),(B(yh),1)]:
 m=B((Q(rl)+Q(rh))/2)
 err=(r-m)*grad(r,yy)[0]*2
 val=sign(m,yy)*sg
 assert val>err and val>-err and val>0
 print('horizontal scaled margin',val,'error bound',err)
def middle(x):
 box=interval('2.0205','2.0208')
 return grad(x,box)[1]>0 and grad(x,box,B(0))[0]>0
print('H_y,H_rr positive',split(middle,Q('.732'),Q('.758')))
print('H_r right',split(lambda x:grad(x,y)[0]>0,Q('.758'),Q('.95')))
hr,hy=grad(r,y);hrr=grad(r,y,B(0))[0];L=2*(y-2*r)
slope=1/L;curv=-16*hy/(hrr*L*L*L)
print('threshold',yl,yh,'slope',slope,'curvature',curv)
assert slope>'.9895099414204' and slope<'.9895099414206'
assert curv>'-45.89124965' and curv<'-45.89124963'
r0=B('.732');u0='2.020609321969734';u1='2.020609321969735'
assert sign(r0,B(u0))<0 and sign(r0,B(u1))>0
y0=interval(u0,u1);s=B('.00798')
def outside(x):
 v=y0+s*(x-r0)
 assert v>2 and v<yl
 a,b=grad(x,v)
 return a+s*b<0
print('H_r + .00798 H_y negative on left',split(outside,Q(0),Q('.732')))
assert -grad(r0,y0)[0]/grad(r0,y0)[1]>s and s>Q(8,1004)
print('left slope',-grad(r0,y0)[0]/grad(r0,y0)[1])
# Independent implicit curvature and near arc, plus all converse requirements.
def arc(x):
 box=interval('2.0205','2.0208')
 hr,hy=grad(x,box)
 if not hy>0:return False
 # sin H via scaled sign at midpoint with Lipschitz bound
 a=B((x.l+x.h)//2,(x.l+x.h)//2)
 for yy,sg in [(B('2.0205'),-1),(B('2.0208'),1)]:
  err=(x-a)*grad(x,yy)[0]*2
  val=sign(a,yy)*sg
  if not (val>err and val>-err and val>0):return False
 yp=-hr/hy
 dr,dy=grad(x,box,yp)
 acc=-(dr+yp*dy)/hy
 if not (acc>'-.5' and acc<'-.20'):return False
 # Narrow Y by bracketing the midpoint, then apply derivative estimate.
 lo=B('2.0205');hi=B('2.0208')
 for _ in range(13):
  mid=(lo+hi)/2
  v=sign(a,mid)
  if v>0:hi=mid
  elif v<0:lo=mid
  else:break
 Y=interval(lo,hi)+yp*(x-a)
 if not (Y>'2.0205' and Y<'2.0208'):return False
 t=1-x;u=Y-2;d=2*t+u;w=t*(1+x)
 ca=(2-x*Y)/d;sa=sq(w*u*(4+u))/d;co=(2*t-u)/d;so=sq(8*t*u)/d
 if not ((ca*ca-sa*sa)*co-2*ca*sa*so>0):return False
 # sin rho=2 sin alpha/(Y-d/2), cos rho=(2 cos alpha-d/2)/(Y-d/2)
 sr=2*sa/(Y-d/2);cr=(2*ca-d/2)/(Y-d/2)
 sz=2*sq(w*(d*d+u*(4+u)))/(d*Y);cz=(2*ca-d)/Y
 j=sq(2*t/d);jj=sq(u/d)
 sm=sr*j+cr*jj;cm=cr*j-sr*jj
 U=2*sz/sr;V=2*sz/so
 # stable half-angle expressions
 a0=2*sz*(sr/(1+cr)+jj/(2*j));q=cz-a0
 H=sz/sm;h=sz/(sr+so/2)
 M=a0+H*cm;b0=2*H*sm*sm/(1+cm)-a0
 if not (H>h and H-h<'.06' and H/h<'1.07' and M-1-q>'.26' and b0>0 and q/(2*(1+2*U+V))>'.006'):return False
 for z,k in [(h,B(1)),(H,j)]:
  if not (U/2>z and U+V-2*z>sq(U*U+4*z*z)):return False
  dd=(U/2-z)*(U/2-z)+U*z*(1-k)
  if not U*U*z*z>4*V*dd*sq(dd):return False
 return True
print('arc and support',split(arc,Q('.732'),Q('.758')))
print('PASS: new exterior comparison extends the K7I proof through gain 1/500.')
# Numerical endpoint enclosure for two values of G via stationarity signs along Y.
for g,ra,rb,outlo,outhi in [
 (Q(1,2000),'.75167305472544','.75167305472545','2.0212261512005','2.0212261512008'),
 (Q(1,500),'.73205523778507','.73205523778508','2.0228357596939','2.0228357596942')]:
 bounds=[]
 for r0,direction in [(B(ra),-1),(B(rb),1)]:
  lo,hi=B('2.0205'),B('2.0208')
  for _ in range(90):
   m=(lo+hi)/2
   if sign(r0,m)>0:hi=m
   else:
    assert sign(r0,m)<0
    lo=m
  a,b=grad(r0,interval(lo,hi))
  assert direction*(a+4*g/(1+2*g)*b)>0
  bounds.append(interval(lo,hi))
 # Y increasing to r* by concavity
 x=interval(ra,rb);y=interval(*bounds);z=(1+2*g)*y-4*g*x
 assert z>outlo and z<outhi
 print('gain',g,'max r bracket',ra,rb,'B certified',outlo,outhi)
