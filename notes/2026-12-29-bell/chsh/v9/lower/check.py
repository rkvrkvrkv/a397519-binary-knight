"""Independent v9 certificate. Python 3.9 or later, standard library."""
from rigorous import *
raw=json.loads(Path(__file__).with_name('witness.json').read_text())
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
pos(p,b,m,l,n,q-M,beta-D('2.07261682935828667562384430464955130994965'),
    D('2.07261682935828667562384430464955130994967')-beta)
print("score bounds times 10^54",beta.l,beta.u,flush=True)
x0,u0,d,alpha,ell,qs,qb,qt,ep,et,ms=map(D,'.474 .852 .456 .105 .122225 .040 .040 .128 .043 .037 .01178038'.split())
Q=q-qs-qt
L=2*b+(d-1)*E; B0=2*(b-d*E)
a=p*c; a1=a+M/2
for mi,ri,Ci,Di,ni in rows:
    y=(1-ri-ri/d)/2-R*ni
    pos(4*y-x0**2)
    a-=mi/(8*y);a1-=mi/(8*y-2*x0**2)
h=1-u0**2
gamma=D('.0369835')
G=lambda x:(1-x**2).sqrt()
pos(a,a1,q-L,B0,L+B0*u0**2-q,2*(q-L)-q*x0,L-B0+2*B0*u0**2-q*G(x0),
    a+q*h/2-q**2/(4*(q-L+B0*h))-gamma,a1+(q*(1-x0)-L)/x0**2-gamma)
mu=2*n*(1+ep); T=2*n*R*(1+et); mt=T+D('.00094')
CY=g*(1+1/ep);Hc=m*mu*20*D('.149')/3
pos(b-CY-2*Hc,2*b*(1+u0**2)-E-q*G(x0)-CY/2-4*Hc-D('.00007738'),
    Q-M,qs*x0-m*alpha,qt*x0-m*ell,C-alpha,D1-ell,
    ms-m*alpha**2*(1/(2*qs)+1/(4*qb)))
a=D('.04125');h=(1-x0)/2;J=1+h*h/x0
A=m/(4*(4*(b-qb)-m*T));B1=m*ell**2/(8*p*R);C1=m*ell**2/(2*qt*x0)
e=mt-T-A*a*a-B1*J-C1*(1+x0)*h*h/2
f=mt-A*ell**2*h**2-B1*(J-1)-C1
k=A*a*ell*h+B1*(J*(J-1)).sqrt()+C1*h
pos(e,f,e*f-k*k-D('.00000923'))
theta=[D(s) for s in ['.027','.088','.149','.058']]
nu=[mu*th*(2*i-2)/(i-2) for th,i in zip(theta,[10,8,5])]+[zero]
for th,j in zip(theta,[10,8,5]):
    pos(1-4*th,1-4*j*th/3)
    assert (j*th).u<=5*theta[2].l
pos(theta[1]-theta[3],theta[2]-theta[3],D('.2209')*R-D('.395')**2)
grid=[[I(x*(B//10**12)) for x in row] for row in raw['grid']]
def idx(s):return [r0[0].l for r0 in grid].index(D(s).l)
assert idx('.474')==0 and idx('1')==len(grid)-1
for hcut in '.60 .84 .848 .894 .904 .916 .932 .940 .952'.split():idx(hcut)
i0=idx('.848');i1=idx('.952')
for i,row in enumerate(grid):
    x,s,v,t,k,h,y=row
    pos(s,v,t,k,h,y)
    assert max(s.u,v.u,t.u,k.u)<=B
    if i<=i0:sh,th=s+D('.31')*mx(zero,D('.6')-x)/D('.126'),t
    elif i>=i1:sh=th=D(1)
    else:
        z=(x-D('.848'))/D('.104')
        factor=z*(1+D('.026')*(1-z)**4+D('.15')*z*(1-z))
        sh,th=[grid[i0][j]+factor*(1-grid[i0][j]) for j in (1,3)]
    if i>=idx('.84'):assert v.l==k.l==B
    assert 0<=min(sh.l,th.l) and max(sh.u,th.u)<=B
    row.extend([sh,th])
    pos(a-(2*T*th-ell*x),a+(2*T*th-ell*x))
def psi(x):return (D('.395')*x-G(x))/D('1.2209').sqrt()
budget=[]
for left,right in zip(grid,grid[1:]):
    x=left[0];y=right[0];pos(y-x)
    ds=(right[7]-left[7])/(y-x);dt=(right[8]-left[8])/(y-x)
    h2=mx(*[(ds*row[8]+dt*row[7])**2 for row in [left,right]])
    speed=D('1.2209')*(R*(1+1/et)*dt**2+(1+1/ep)*h2)/(x/G(x)+D('.395'))**2
    pos(p-g*speed-D('.02362'))
    budget.append((1-(g*speed/p).sqrt())*(psi(y)-psi(x)))
for j,(lo,hi,mar) in enumerate([('.904','.916','.0001074'),('.932','.940','.0001538')]):
    for i in range(idx(lo)):
        delta=psi(D(hi))-psi(grid[i+1][0])
        used=sum(budget[i+1:idx(hi)])
        hmin=I(min(grid[i][7].l,grid[i+1][7].l))*I(min(grid[i][8].l,grid[i+1][8].l))
        pos(p*used*(2*delta-used)-m*nu[j+1]*(1-hmin)**2-D(mar))
print('scalar and integrated bounds passed',flush=True)


nodes=0
def quad(mat,d):  # homogeneous extension over two positive quadrants
    global nodes
    nodes+=1
    if all(min(row)>0 for row in mat):return True
    if d>96 or min(mat[0][0],mat[0][-1],mat[-1][0],mat[-1][-1])<=0:return False
    # positive half-planes V>=U or U>=V in one homogeneous coordinate
    k=len(mat)-1
    plus=[[sum(row[i]*comb(k-i,j-i) for i in range(j+1))*(2**(k-j)) for j in range(k+1)] for row in mat]
    if not quad(list(zip(*plus)),d+1):return False
    minus=[[sum(row[i]*comb(i,j) for i in range(j,k+1))*(2**j) for j in range(k+1)] for row in mat]
    return quad(list(zip(*minus)),d+1)
def positive(w,n):
    # substitute s=U/(U+V), t=Y/(Y+Z) and clear the denominators
    v=[[0]*(n+1) for i in range(n+1)]
    for (i,j),z in w.items():
        for h in range(i,n+1):
            for k in range(j,n+1):v[h][k]+=z*comb(n-i,h-i)*comb(n-j,k-j)
    return quad(v,0)

def radical(X,W,S,A,rho,nu0,loss):
    # Z descending from the full scalar test; all signs before the root reversed
    C0=C-alpha; D0=D1-ell
    v=M/(2*Q); y=C0*S-D0*A
    if X.bound().l>=D('.894').l:
        W+=nu0*(1-S*A)**2
    else:rho+=nu0
    z={(0,0):1+r-W-ms*X*S**2-mt*A**2-rho*(S*A)**2-v*X*y**2-2*loss,
       (1,0):-C*X-r+2*ms*X*S+2*v*X*C0*y,(0,1):-D1*X-r+2*mt*A-2*v*X*D0*y,
       (2,0):c*n-ms*X-v*X*C0**2+loss,(0,2):(1+R)*n-mt-v*X*D0**2+loss,
       (1,1):-r+2*rho*S*A+2*v*X*C0*D0,(2,2):P(-rho)}
    # Tangent to G gives affine roof. Each polynomial in x is bounded below
    # by its linear truncation minus the absolute Taylor tail. Test both ends.
    h=X.c[0]
    tangent=(1-X*h)/G(h)
    for sign in (-1,1):
        a={ij:pol.bound(sign).l for ij,pol in z.items()}
        K=tangent.bound(sign).u
        if K<0 or not positive(a,2):return False
        sq={}
        for (i,j),v in a.items():
            for (p0,q0),w in a.items():
                m0=i+p0,j+q0
                sq[m0]=sq.get(m0,0)+v*w
        for i in (0,2):
            for j in (0,2):sq[(i,j)]+=K*K*(1 if i!=j else -1)
        if not positive(sq,4):return False
    return True

def test(left,right,j):
    X,S,V,A,Y,H,L,sh,th=[P((a+b)/2,(b-a)/2) for a,b in zip(left,right)]
    x=X.bound()
    exact=left[0].l>=D('.84').l
    base=2*b-p*c*X**2+q*(X-1)
    normal=base
    top=[base]
    den=P(1)
    rho=mu*(1-theta[j]);lam=mu*theta[j]*(1+1/(1-4*theta[j]))
    pa=sh.bound();pb=th.bound();h=pa*pb
    Apr=r-2*lam+alpha*x-2*ms*x*(pa if exact else S.bound())
    Bpr=r+ell*x-2*mt*pb; Cpr=r-2*rho*h
    ym=I(Cpr.mag()); cost=rho+nu[j]*(1-h)
    Us=x*(1-M/Q)*(C-alpha)+Apr-ym-2*(cost-(1+R)*n)
    Ut=x*(1-M/Q)*(D1-ell)+Bpr-ym-2*(cost-mt-c*n)
    if min((Apr-ym).l,(Bpr-ym).l,(rho+Cpr).l,Us.l)<0:return 'orientation'
    if not exact and Ut.l<0:return 'pad'
    loss=I(max(0,(-Ut/2).u))
    penalties=[mx(zero,g*(2+2*R)-gamma*p*R*x**2/(gamma+p*R)),zero]
    for i,((mi,ri,Ci,Di,ni),s0,t0,Hi) in enumerate(zip(rows,[S,V],[A,Y],[H,L])):
        s=s0.bound();t=t0.bound();h=Hi.bound()
        a=X*(Ci*s0+Di*t0)+ri*(s0+t0+s0*t0-1)-1-ni*(c*s0**2+(1+R)*t0**2)+Hi*(1-s0**2)/2
        kmax=X*Di+2*(ri-(1+R)*ni)
        k=mx((1-x**2)/h,kmax.bound())
        vals=[Hi*a+w*(1-t0**2)/2 for w in [1-X**2,Hi*kmax]]
        top=[prior*Hi+val*mi*den for prior in top for val in vals];den*=Hi
        gs=x*Ci+ri*(1+t)-(h+2*c*ni)*s
        gt=x*Di+ri*(1+s)-(k+2*(1+R)*ni)*t
        for z in range(2):
            if z and exact and i==0:continue
            co,si=(Ci-alpha,Di-ell) if z and i==0 else (Ci,Di)
            drift=x*M/(q if not z else Q)
            aa=h+2*c*ni-drift*co**2
            bb=k+2*(1+R)*ni-drift*si**2
            cc=I((drift*co*si-ri).mag())
            if not z:
                penalties[z]+=mi*ri*mx(zero,2*d-s-t)
                aa-=ri/d;bb-=ri/d
            elif i==0:
                K=rho+nu[j]
                if left[0].l<D('.6').l:
                    penalties[z]+=mi*6*K*((sh-s0)*A).bound()**2
                    K=6*K/5
                aa-=2*ms*x+2*K*t**2
                bb-=2*mt+2*K
                cc+=2*K*t
            aa=I(aa.l);bb=I(bb.l);cc=I(cc.u)
            det=aa*bb-cc*cc
            if min(aa.l,bb.l,det.l)<=0:return 'matrix'
            penalties[z]+=mi*(bb*gs**2+aa*gt**2+2*cc*I(gs.mag())*I(gt.mag()))/(2*det)
    err=penalties[0] if exact else mx(*penalties)
    worst=max((item+den*err).bound().u for item in top)
    if worst>=0:return 'base'
    if exact:
        assert V.bound().l==Y.bound().l==B
        W=(base+l*((C2+D2)*X+2*u-1)+penalties[1])/m
        if not radical(X,W,sh,th,rho,nu[j],loss):return 'radical'
    return worst

for j,(lo,hi) in enumerate([('.474','.916'),('.904','.940'),('.932','1'),('.474','.932')]):
    slots=[(grid[i],grid[i+1],0) for i in range(idx(lo),idx(hi))]
    leaves=depth=0
    worst=-B
    while slots:
        a,b0,lev=slots.pop()
        result=test(a,b0,j)
        if type(result) is int:
            leaves+=1;depth=max(depth,lev)
            worst=max(worst,result)
        else:
            assert lev<18,(j,a[0],b0[0],result)
            mid=[(s+t)/2 for s,t in zip(a,b0)]
            slots.extend([(a,mid,lev+1),(mid,b0,lev+1)])
    print(lo,hi,'cells',leaves,'depth',depth,'cleared quadratic upper bound x10^54',worst,flush=True)
print('PASS, positive quadrant nodes',nodes)

