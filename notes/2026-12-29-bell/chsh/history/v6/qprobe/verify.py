"""Fixed-point / Bernstein test for the constrained-line probe.
Adapted from v5 bracket/verify.py and arith.py. See the accompanying note."""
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
    E=n(0);c=1-R
    B=S*C-T*E
    z={(0,0):1+r-W-T*T*mu-S*S*my-X*B*B*q0,
       (1,0):-X*C-r+X*B*(2*C*q0),
       (0,1):-X*D-r+T*(2*mu)-X*B*(2*E*q0),
       (2,0):c*nu-X*(C*C*q0),
       (0,2):(1+R)*nu-mu-X*(E*E*q0),
       (1,1):S*(2*my)-r+X*(2*C*E*q0),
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
    assert raw['params']==[619585359250,90356232819,62386135069,31751218245,129987597051,105113780268,82911130573,214231363371,104232336746,238595096550,72015885741,0]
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
    limit=1-2*(beta-2)/(c*(2*Q-beta))
    positive(beta-decimal('2.07263711522814210'),decimal('2.07263711522814211')-beta,decimal('.34373669717671')-limit)
    x0=decimal('.55')
    for j in range(550):
        x=I(j*(U//1000),(j+1)*(U//1000))
        G=(1-x*x).sqrt()
        V=2*b-p*c*x*x+q*(x-1)
        for m,r,C,D,nu in rows:
            T=G-2*nu*R;A=x*C+r;B=x*D+r
            positive(T-r)
            V+=m*(G-1-r+((A*A+B*B)*T+2*r*A*B)/(2*(T*T-r*r)))
        positive(-V)
    theta=param(raw['th']);positive(theta,1-4*theta)
    mt=2*N*R;mu=2*N
    eta=decimal('.81')
    positive(q-m1*eta*rows[0][2]/(1-eta))
    reserve=q-m1*eta*rows[0][2]/(1-eta)
    positive(mt-m1*rows[0][3]*rows[0][3]/(2*reserve))
    knots=[list(map(param,z)) for z in raw['grid']]
    assert knots[0][0].l==x0.l and knots[-1][0].h==U
    for x,s,u,t,v,H,H2 in knots:
        positive(s,u,t,v,H,H2)
        assert max(s.h,u.h,t.h,v.h)<=U
        positive(s+t,u+v)
    points=[[decimal(c) for c in a.split()[:3]] for a in """0.83 .476025 .559993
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
    x=decimal('.926')
    der=(2*mu*(1-theta+R)-2*r1-x*rows[0][3]+decimal('.000005'))/(2*mu*(R+(1-theta)*(1-2*theta)))
    points.append([x,1-(1-2*theta)*der,1-der])
    for row in knots:
        x=row[0]
        if x.l<points[0][0].l:row.extend([row[1]*row[3],row[3]])
        elif x.l>=points[-1][0].l:
            der=(2*mu*(1-theta+R)-2*r1-x*rows[0][3]+decimal('.000005'))/(2*mu*(R+(1-theta)*(1-2*theta)))
            row.extend([1-(1-2*theta)*der,1-der])
        else:
            a,b0=next((l,v) for l,v in zip(points,points[1:]) if l[0].l<=x.l<v[0].l)
            row.extend(a[j]+(x-a[0])*(b0[j]-a[j])/(b0[0]-a[0]) for j in (1,2))
        for e in row[7:]:assert 0<=e.l<=e.h<=U
    def bound(left,right):
        P=[Poly(a,b0) for a,b0 in zip(left,right)]
        X=P[0];x=X.hull()
        base=2*b-X*X*(p*c)+(X-1)*q
        values=[base]
        costs=[n(0),n(0)]
        exact=x.l>=decimal('.83').l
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
            tests=[(h,k,r)]
            if i==0:
                th=n(0) if x.l<decimal('.873').l else theta if x.l>=decimal('.914').l else I((x.l+x.h)//2-decimal('.873').l)*5
                assert th.l>=0 and 4*th.h<U
                my=mu*(1-th)
                lam=mu*th*(1+n(1)/(1-4*th))
                muplus=mu*th*2*(1-th)/(1-2*th)
                sl,tl=(P[7].hull(),P[8].hull()) if exact else (s*t,t)
                B2=r+x*D-2*mt*tl;Y=r-2*my*sl;d0=abs(Y)
                pm=r+eta*x*C-2*lam-d0
                if min(pm.l,(my+Y).l)<0:return 'orientation'
                if exact:
                    for u in [left,right]:
                        if (r+u[0]*D-2*mt*u[8]-abs(r-2*my*u[7])).l<0:return 'orientation'
                elif (B2-d0).l<0:return 'orientation'
                sur=my+muplus*(1-sl)
                stest=pm-2*(sur-(1+R)*nu)
                ttest=B2-d0-2*(sur-mt-c*nu)
                if stest.l<0 or (ttest.l<0 and not exact):return ('padding',stest,ttest)
                loss=I(max(0,(-ttest/2).h))
                if not exact:
                    tests=[(h+2*c*nu-2*my*t*t,k+2*(1+R)*nu-2*mt-2*my,r+2*my*t)]
                else:tests=[]
            for j,(A0,D0,B0) in enumerate(tests):
                a1=I(A0.l);d1=I(D0.l);b1=I(B0.h)
                det=a1*d1-b1*b1
                if min(a1.l,d1.l,det.l)<=0:return ('matrix',i,j)
                costs[j]+=m*(d1*gs*gs+a1*gt*gt+2*b1*gs*gt)/(2*det)
        if exact:
            assert s.l==t.l==U and nu.h==0
            W=(base+(X*(C+D)+2*r-1)*m+costs[0])/m1
            _,r,C,D,nu=rows[0]
            W=W+(1-P[7])*(1-P[7])*muplus
            ma=my
            if not surface(X,W,P[7],P[8],r,C,D,nu,n(0),R,mt,ma,loss):return 'radical'
        elif max(ceiling(v,costs[0],den) for v in values)>=0:return 'low'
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
if __name__=='__main__':run(sys.argv[1] if len(sys.argv)>1 else 'tuned.json')
