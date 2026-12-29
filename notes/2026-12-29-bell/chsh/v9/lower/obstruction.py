"""Rigorous diagonal-class counterexample. No scipy needed."""
from rigorous import *
raw=json.loads(Path(__file__).with_name('proposal.json').read_text())
p,b,m,l,r,u,w,z,t1,t2,n,no=(I(x*(B//10**12)) for x in raw['params'])
assert no.l==no.u==0
R=D(2).sqrt()/2; c=1-R
g=m*n; M=m+l; E=m*r+l*u; q=1-p-E-M-g
def trig(x):return (1-x*x)/(1+x*x),2*x/(1+x*x)
C,D1=(R*j for j in trig(w));C2,D2=(R*j for j in trig(z))
rows=[(m,r,C,D1,n),(l,u,C2,D2,zero)]
beta=2*R*b+p+q
for (mi,ri,Ci,Di,ni),t in zip(rows,[t1,t2]):
    co,si=trig(t)
    pos(mi,ri,Ci-Di,Di,si,co-si)
    beta+=mi*(co*(Ci/R+ri)+si*(Di/R+ri)+ni*(co**2-si**2))
beta=2*beta/(1+b)
pos(p,b,m,l,n,q-M,beta-D('2.07264365'),D('2.07264367')-beta)
print("Trial score x10^54",beta.l,beta.u,flush=True)
x0=D('.474')
pos(q-2*p*c*x0)
small=2*b+q*(x0-1)-p*c*x0**2
for mi,ri,Ci,Di,ni in rows:
    small+=mi*(-ri+((Ci*x0+ri)**2+(Di*x0+ri)**2)/(2*(1-ri)))
print("small bound",small,flush=True)
def test(left,right):
    X,S,V,A,Y,H,L=[P((a+b)/2,(b-a)/2) for a,b in zip(left,right)]
    x=X.bound()
    Top=[2*b-p*c*X**2+q*(X-1)]
    den=P(1);marg=zero
    for (mi,ri,Ci,Di,ni),s0,t0,Hi in zip(rows,[S,V],[A,Y],[H,L]):
        s=s0.bound();t=t0.bound();h=Hi.bound()
        a=X*(Ci*s0+Di*t0)+ri*(s0+t0+s0*t0-1)-1-ni*(c*s0**2+(1+R)*t0**2)+Hi*(1-s0**2)/2
        kmax=X*Di+2*(ri-(1+R)*ni)
        k=mx((1-x**2)/h,kmax.bound())
        vals=[Hi*a+w*(1-t0**2)/2 for w in [1-X**2,Hi*kmax]]
        Top=[prior*Hi+val*mi*den for prior in Top for val in vals];den*=Hi
        gs=x*Ci+ri*(1+t)-(h+2*c*ni)*s
        gt=x*Di+ri*(1+s)-(k+2*(1+R)*ni)*t
        aa=I((h+2*c*ni).l);bb=I((k+2*(1+R)*ni).l)
        det=aa*bb-ri**2
        if min(aa.l,bb.l,det.l)<=0:return 1
        marg+=mi*(bb*gs**2+aa*gt**2+2*ri*I(gs.mag())*I(gt.mag()))/(2*det)
    return max((item+den*marg).bound().u for item in Top)

grid=[[I(x*(B//10**12)) for x in row] for row in raw['grid']]
assert grid[0][0].l==x0.l and grid[-1][0].l==B
for row in grid:pos(*row)
todo=[]
for a,b0 in zip(grid,grid[1:]):
    pos(b0[0]-a[0]);todo.append((a,b0,0))
worst=-B
leaves=0
while todo:
    a,b0,lev=todo.pop()
    val=test(a,b0)
    if val<0:
        leaves+=1;worst=max(worst,val)
    else:
        assert lev<20,(a[0],lev)
        mid=[(s+t)/2 for s,t in zip(a,b0)]
        todo.extend([(a,mid,lev+1),(mid,b0,lev+1)])
print("Taylor cells",leaves,"max cleared upper x10^54",worst)
x=D('.98614')
base=2*b-p*c*x*x+q*(x-1)
for mi,ri,Ci,Di,ni in rows:base+=mi*(x*(Ci+Di)+2*ri-1-2*ni)
z=D('.14')
ca,sa=trig(z);cb,sb=trig(-R*z)
a=(1+ca)/2
gain=n*((1+R)*(1-a*cb)-(R/2+D('.25'))*2*R*sa*sb)-(x*D1+2*r)*(1-(a+cb)/2)
print("base, rotation, F-1/2",base,gain,(base+m*gain)/(4*(1+b)))
pos(-small,-base,(base+m*gain)/(4*(1+b))-D('.00001'))
