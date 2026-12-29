"""Fixed-point / Bernstein test for the anisotropic v5 witness.
Adapted from the v4 audit integer.py and arith.py. See the accompanying note."""
from arith import *
from math import comb
from functools import lru_cache

def bern(A):
    return [[sum(v*comb(k-i,l-i) for i,v in enumerate(row[:l+1])) for l in range(k+1)] for row in A for k in [len(row)-1]]
def tr(M):return list(zip(*M))
def halves(M):
    k=len(M)-1
    zero=[[sum(x*comb(k-j,i-j) for j,x in enumerate(z[:i+1]))<<(k-i) for i in range(k+1)] for z in M]
    one=[[sum(z[j]*comb(j,i) for j in range(i,k+1))<<i for i in range(k+1)] for z in M]
    return tr(zero),tr(one)
calls=[0,0]
def prove(A,n=0):
    calls[0]+=1
    if all(min(z)>0 for z in A):return True
    if min(A[0][0],A[0][-1],A[-1][0],A[-1][-1])<=0:return False
    if n>=80:return False
    return all(prove(B,n+1) for B in halves(A))
def check(a,g):
    # a_ij are lower bounds on the coefficients, g is an upper bound
    calls[1]+=1
    m=[[a.get((i,j),0) for j in range(3)] for i in range(3)]
    if not prove(bern(tr(bern(m)))):return False
    v=[[0]*5 for _ in range(5)]
    for (i,j),x in a.items():
        for (h,k),y in a.items():v[h+i][k+j]+=x*y
    for i in (0,2):
        for j in (0,2):v[i][j]+=g*g*(1 if i!=j else -1)
    return prove(bern(tr(bern(v))))
def elev(p,m):
    return (p*Poly(*[n(1)]*(m-p.d+1))).b if m!=p.d else p.b
def surface(X,W,S,T,r,C,D,nu,q0,R,mu,my,loss):
    # Z = - W (row-independent signed score) - row polynomial
    # W is a polynomial upper bound on the other terms divided by first weight
    E=D-decimal('0.12285000');c=1-R
    B=S*C-T*E
    z={(0,0):1+r-W-T*T*mu-S*S*T*T*my-X*B*B*q0,
       (1,0):-X*C-r+X*B*(2*C*q0),
       (0,1):-X*D-r+T*(2*mu)-X*B*(2*E*q0),
       (2,0):c*nu-X*(C*C*q0),
       (0,2):(1+R)*nu-mu-X*(E*E*q0),
       (1,1):S*T*(2*my)-r+X*(2*C*E*q0),
       (2,2):Poly(-my)}
    z[0,0]=z[0,0]-2*loss;z[2,0]=z[2,0]+loss;z[0,2]=z[0,2]+loss
    # Linear tangent to the semicircle over the current x interval
    x=X.hull()
    if x.h==U and x.l==U:return False
    h=I((x.l+x.h)//2)
    g=(1-X*h)/(1-h*h).sqrt()
    deg=max(t.d for t in z.values())
    A={ij:elev(t,deg) for ij,t in z.items()}
    for j,w in enumerate(elev(g,deg)):
        if w.l<0 or not check({ij:t[j].l for ij,t in A.items()},w.h):return False
    return True


def run(file):
    raw=json.loads((Path(__file__).parent/file).read_text())
    assert raw['params']==[626523237785,90868906918,55277968116,31614039076,114093804418,103138564598,87534309763,206176415014,109707509007,231041373254,50485131300,0]
    p,b,m1,m2,r1,r2,z1,z2,v1,v2,N,N2=map(param,raw['params'])
    assert N2.l==N2.h==0
    M=m1+m2;E=m1*r1+m2*r2;q=1-p-E-M-m1*N
    positive(p,b,q,q-M,m1,m2,r1,r2,N)
    Q=n(2).sqrt();R=Q/2;c=1-R
    rows=[]
    beta=b*Q+p+q
    for m,r,z,v,nu in [(m1,r1,z1,v1,N),(m2,r2,z2,v2,N2)]:
        C,D=trig(z);co,si=trig(v)
        positive(C-D,D,co-si,si)
        beta+=m*(co*(C+r)+si*(D+r)+nu*(co*co-si*si))
        rows.append((m,r,C*R,D*R,nu))
    beta=beta*2/(1+b)
    print((Path(__file__).parent/file).name,'score bounds scaled by 10^36',beta.l,beta.h,flush=True)
    positive(beta-decimal('2.07261202678387644'),decimal('2.07261202678387645')-beta)
    positive(decimal('0.2209')*R-decimal('0.395')*decimal('0.395'))

    x0=decimal('0.474');u0=decimal('0.852');d=decimal('0.456')
    ep=decimal('0.03630000');et=decimal('0.03700000');chi=decimal('0.95000000')
    qt=decimal('0.15700000');ell=decimal('0.12285000')
    positive(q-qt-M,rows[0][3]-ell,z1,z2,v1,v2)
    T=1-u0*u0
    L=2*b+(d-1)*E;B=2*(b-d*E)
    A=p*c;Af=A+M/2
    for m,r,C,D,nu in rows:
        a=(1-r-r/d)/2-R*nu
        positive(a-x0*x0/4)
        A-=m/(8*a)
        Af-=m/(8*a-2*x0*x0)

    positive(A,Af,B,q-L,2*(q-L)-q*x0)
    loss=min2(A+q*T/2-q*q/(4*(q-L+B*T)),Af+(q*(1-x0)-L)/(x0*x0))
    mix=loss*x0*x0*p*R/(p*R+loss)-m1*N*(2+2*R)
    positive(loss,L+B*u0*u0-q,L-B+2*B*u0*u0-q*(1-x0*x0).sqrt())
    print('small margin',loss,'unadjusted comparison',mix)
    knots=[list(map(param,z)) for z in raw['grid']]
    assert knots[0][0].l==x0.l and knots[-1][0].h==U
    for x,s,u,t,v,H,H2 in knots:
        positive(s,u,t,v,H,H2)
        assert max(s.h,u.h,t.h,v.h)<=U
        positive(s+t,u+v)
    # Use the joint squared Lipschitz bound, evaluated before taking max over cells.
    floor=next(r for r in knots if r[0].l==decimal('0.84800000').l)
    last=decimal('0.95000000')
    for row in knots:
        for i in [1,3]:
            j=row[0]
            assert j.l!=last.l or j.h==last.h
            if j.l<=floor[0].h:
                row.append(row[i])
            elif j.l>=last.l:
                row.append(n(1))
            else:
                z=(j-floor[0])/(last-floor[0])
                u=(last-j)/(last-floor[0])
                row.append(floor[i]+(1-floor[i])*z*(1+decimal('.026')*u*u*u*u+decimal('.15')*z*u))
        if j.l<=decimal('.6').l:
            row[7]=row[7]+decimal('.25')*(decimal('.6')-j)/decimal('.126')
        assert 0<=row[7].l<=row[7].h<=U and 0<=row[8].l<=row[8].h<=U
    assert any(z[0].l==decimal('.60').l for z in knots)
    assert any(z[0].l==last.l for z in knots)
    assert any(z[0].l==decimal('.84').l for z in knots)
    lip=0;lt=ly=0
    for left,right in zip(knots,knots[1:]):
        x=left[0];width=right[0]-x;positive(width)
        s=Poly(left[7],right[7]);t=Poly(left[8],right[8])
        ds=(right[7]-left[7])/width;dt=(right[8]-left[8])/width
        dy=(s*dt+t*ds).hull()
        factor=(1-x*x)/(x*x)
        lt=max(lt,(factor*dt*dt).h);ly=max(ly,(factor*dy*dy).h)
        lip=max(lip,(factor*decimal("1.2209")/(1+decimal(".395")*factor.sqrt())/(1+decimal(".395")*factor.sqrt())*((1+n(1)/et)*R*dt*dt+(1+n(1)/ep)*dy*dy)).h)

    assert any(z[0].l==chi.l for z in knots)
    assert all(z[7].l==z[8].l==U for z in knots if z[0].l>=chi.l)
    CY=m1*N*(1+n(1)/ep)
    # Charge the clipped derivative of the scalar reference pair
    # to a linear functional of (-G,sqrt(R)*x) of norm at most one.
    flag=p-m1*N*I(lip)
    theta=decimal('0.06600000')
    mu=2*N*(1+ep)
    mass=m1*mu*theta*12
    positive(theta,n(1)-12*theta,flag,b-CY-2*mass,2*b*(1+u0*u0)-E-q*(1-x0*x0).sqrt()-CY/2-4*mass,qt*x0-m1*ell)
    my=mu*(1-theta)
    muplus=mu*theta*5/2
    lam=mu*theta*(1+n(1)/(1-4*theta))
    A0=2*N*(1+et)*R
    a1=decimal('0.03138000');a2=(1-x0)/2; G=1+a2*a2/x0
    for row in knots:
        positive(a1-abs(2*A0*row[8]-ell*row[0]))
    # Full central plane subtraction in the half-Frobenius norm.
    C0=4*b-m1*A0;positive(C0)
    k0=m1/(4*C0);k1=m1*ell*ell/(8*p*R);k2=m1*ell*ell/(2*qt*x0)
    t0=decimal('0.00067000')
    off=k0*a1*ell*a2+k1*(G*(G-1)).sqrt()+k2*a2
    # Harmonic-mean refinement for the D^2 term in the f square.
    f=t0-k0*a1*a1-k1*G-k2*a2*a2*(1+x0)/2
    d0=A0+t0-k0*ell*ell*a2*a2-k1*(G-1)-k2
    positive(f,d0,f*d0-off*off)
    gamma=loss
    mt=A0+t0
    print('costs',flag.l/U,(b-CY).l/U,'mu',mt,my,'det',(f*d0-off*off).l/U)
    def bound(left,right):
        P=[Poly(a,b0) for a,b0 in zip(left,right)]
        X=P[0];x=X.hull()
        base=2*b-X*X*(p*c)+(X-1)*q
        values=[base]
        costs=[n(0),n(0)]
        exact=x.l>=decimal('.84').l
        for i,(m,r,C,D,nu) in enumerate(rows):
            S,T,H=[P[k+i] for k in [1,3,5]]
            s,t,h=S.hull(),T.hull(),H.hull()
            # Polynomial majorant: split the max into both competing branches.
            # Store numerator terms temporarily, clear all H by multiplying.
            K0=1-X*X;K1=X*D+2*(r-(1+R)*nu)
            k=max2(K0.hull()/h,K1.hull())
            a=X*(S*C+T*D)+((1+S)*(1+T)-2)*r-1+H*(1-S*S)/2-(S*S*c+T*T*(1+R))*nu
            f0=a*H+K0*(1-T*T)/2
            f1=a*H+K1*H*(1-T*T)/2
            if i==0:den=H
            else:den=den*H
            prevden=1 if i==0 else P[5]
            values=[prev*H+choice*m*prevden for prev in values for choice in [f0,f1]]
            # Remaining gradient and matrix inequalities on the whole cell.
            gs=abs(x*C+r*(1+t)-(h+2*c*nu)*s)
            gt=abs(x*D+r*(1+s)-(k+2*(1+R)*nu)*t)
            drift=x*M/q
            aa=h+2*c*nu-drift*C*C
            dd=k+2*(1+R)*nu-drift*D*D
            zz=abs(drift*C*D-r)

            costs[0]+=m*r*max2(n(0),2*d-s-t)
            tests=[(aa-r/d,dd-r/d,zz)]
            drift=x*M/(q-qt)
            if i==0:

                sl,tl=P[7].hull(),P[8].hull();B2=r+x*ell-2*mt*tl;Y=r-2*my*sl*tl;d0=abs(Y)
                if min((r-d0-2*lam).l,(B2-d0).l,(my+Y).l)<0:return 'orientation'
                D2=D-ell
                sur=my+muplus*(1-sl*tl)
                stest=(x-drift)*C+r-d0-2*lam-2*(sur-(1+R)*nu)
                ttest=(x-drift)*D2+B2-d0-2*(sur-mt-c*nu)
                if stest.l<0 or (ttest.l<0 and not exact):return 'padding'
                loss=I(max(0,(-ttest/2).h))
                if not exact:
                    high=my+muplus
                    if x.l<decimal('.6').l:
                        diff=(sl-s)*tl
                        costs[1]+=m*high*diff*diff*6
                        high=high*6/5
                    tests.append((h+2*c*nu-drift*C*C-2*high*t*t,
                            k+2*(1+R)*nu-drift*D2*D2-2*mt-2*high,
                            abs(drift*C*D2-r)+2*high*t))
            else:
                tests.append((h-drift*C*C,k-drift*D*D,abs(drift*C*D-r)))
            for j,(A0,D0,B0) in enumerate(tests):
                a1=I(A0.l);d1=I(D0.l);b1=I(B0.h)
                det=a1*d1-b1*b1
                if min(a1.l,d1.l,det.l)<=0:return ('matrix',i,j)
                costs[j]+=m*(d1*gs*gs+a1*gt*gt+2*b1*gs*gt)/(2*det)
        mixed=costs[0]+max2(n(0),m1*N*(2+2*R)-gamma*x*x*p*R/(p*R+gamma))
        top=max(ceiling(v,mixed if exact else max2(mixed,costs[1]),den) for v in values)
        if top>=0:return 'base'
        if exact:
            assert s.l==t.l==U and nu.h==0
            W=(base+(X*(C+D)+2*r-1)*m+costs[1])/m1
            _,r,C,D,nu=rows[0]
            if x.l>=decimal("0.894").l:
                W=W+(1-P[7]*P[8])*(1-P[7]*P[8])*muplus
                ma=my
            else:ma=my+muplus
            if not surface(X,W,P[7],P[8],r,C,D,nu,M/(2*(q-qt)),R,mt,ma,loss):return 'radical'
        return -1
    leaves=depth=0
    stack=[(l,h,0) for l,h in zip(knots,knots[1:])]
    while stack:
        l,h,j=stack.pop()
        val=bound(l,h)
        if val==-1:leaves+=1;depth=max(depth,j)
        else:
            assert j<19,(l[0],h[0],val)
            mid=[(a+c)/2 for a,c in zip(l,h)]
            stack.extend([(l,mid,j+1),(mid,h,j+1)])
    print('PASS transfer certificate',leaves,depth,calls,flush=True)
if __name__=='__main__':run(sys.argv[1] if len(sys.argv)>1 else 'witness.json')
