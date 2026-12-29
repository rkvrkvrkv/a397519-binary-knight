"""Exact checks for Bell-Threshold examples. Standard library only.
Run python3 verify_VPB.py. In the qubit test all probabilities are
computed from the actual local projections and Schmidt amplitudes.
"""
from fractions import Fraction as F
from itertools import product


def need(x):
    if not x:
        raise ArithmeticError('verification failed')


def score(a,b,p,eta):
    # Original Eq. (1) with the extra correction in Eq. (2).
    n=len(a)
    return (-a[0]/eta-sum(b[1:])+sum(p[0])+sum(p[y][y] for y in range(1,n))
            -sum(p[x][y] for x in range(n) for y in range(x)))


def local(n):
    best={}
    for bits in product(range(2),repeat=2*n):
        a,b=bits[:n],bits[n:]
        p=[[x*y for y in b] for x in a]
        for eta in [F(1),F(3,7),F(1,n)]:
            v=score(a,b,p,eta)
            best[eta]=max(v,best.get(eta,-100))
            reform=(-a[0]/eta+sum(p[0])
                    -sum((1-a[y])*b[y] for y in range(1,n))
                    -sum(p[x][y] for x in range(n) for y in range(x)))
            need(reform==v)
            need(score(a,[v0*eta for v0 in b],
                       [[v0*eta for v0 in row] for row in p],F(1))==eta*v)
            if n==3:
                # Earlier 2007 convention, no detection means the
                # designated event is true rather than false.
                i,j,k=1-a[0],a[2],a[1]
                u,vv,w=[1-t*eta for t in b]
                old=i*(u+vv+w)+j*(u+vv-w)+k*(u-vv)-2*i-j-u
                need(old==eta*v)
    need(not any(best.values()))
    print("deterministic words N =",n,"count",4**n,"all maxima zero")


def transpose(a):
    return [list(row) for row in zip(*a)]


def mul(a,b):
    return [[sum(x*y for x,y in zip(row,col)) for col in transpose(b)] for row in a]


def outer(x):
    norm=sum(a*a for a in x)
    return [[a*b/norm for a in x] for b in x]


def tr(a):
    return sum(a[i][i] for i in range(len(a)))


def qubit(t,eta):
    r=t*t
    # In laboratory bases P2=|+><+|, P3=|1><1|.
    # Both local Schmidt bases are (1,t),(-t,1), normalized.
    # In the Schmidt bases Alice's positive effects follow.
    a=[outer([F(1),0]),outer([1+t,1-t]),outer([t,F(1)])]
    ty=[(-1-2*t+t*t)/(3-2*t+t*t),(1-2*t-t*t)/(3+2*t+t*t),1/t]
    b=[outer([F(1),r*u]) for u in ty]
    for e in a+b:
        need(mul(e,e)==e and tr(e)==1)
    D=[[r,0],[0,F(1)]]
    rho=mul(D,D)
    norm=tr(rho)
    probA=[tr(mul(x,rho))/norm for x in a]
    probB=[tr(mul(y,rho))/norm for y in b]
    joint=[[tr(mul(mul(D,mul(x,D)),transpose(y)))/norm for y in b] for x in a]
    val=score(probA,probB,joint,eta)
    m=[(1+t*t)/(3-2*t+t*t),(1+t*t)/(3+2*t+t*t),F(0)]
    R=sum((1-c)/(1+r*r*u*u) for c,u in zip(m,ty))
    need(R>F(7,3)-4*t*t and R<F(7,3))
    need(val==probA[0]*(R-1/eta))
    return val


def simplex(d,n):
    eta=F(1001,1000*d)
    p=F(1,10000*d*d)
    q=1/(1+p*(d-1)**2/(1-p))
    a=[p]+[(p+(1-p))/d]*(d-1)+[F(0)]*(n-d)
    b=[p*q*d]*d+[F(0)]*(n-d)
    joint=[[p*q]*d+[F(0)]*(n-d)]
    joint.extend([[b[j] if j==i else F(0) for j in range(n)]
                  for i in range(1,n)])
    v=score(a,b,joint,eta)
    need(v==p*(d*q-1/eta) and v>0)


for n in range(2,7):
    local(n)
for d in range(2,21):
    simplex(d,d)
    simplex(d,25)
print("simplex table including padded settings PASS")
for eta,t in [(F(429,1000),F(1,40)),(F(3,7)+F(1,10**12),F(1,10**6)),
              (F(3,7)+F(1,10**30),F(1,10**15))]:
    v=qubit(t,eta)
    need(v>0 and qubit(t,F(3,7))<0)
    print("eta",eta,"t",t,"exact positive witness",v)
