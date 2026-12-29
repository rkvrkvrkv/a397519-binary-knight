"""Independent scalar trace and determinant checks for the version 4 tilt.
Adapted from upper_det.py of the technical audit. Read fine.json from argv.
Python 3.11 standard library, with sparse integral polynomials over Z[sqrt(2)].
"""
from math import comb,factorial

# Scalar p+q sqrt(2) as an integer pair.
def add(x,y): return x[0]+y[0],x[1]+y[1]
def mul(x,y): return x[0]*y[0]+2*x[1]*y[1],x[0]*y[1]+x[1]*y[0]
def scale(x,n): return x[0]*n,x[1]*n
def nonnegative(x):
    a,b=x
    if a>=0: return b>=0 or a*a>=2*b*b
    return b>0 and a*a<=2*b*b

# Sparse bivariate polynomials.
class P(dict):
    def __init__(self, terms):
        if isinstance(terms,int): terms=(terms,0)
        if isinstance(terms,tuple): terms={(0,0):terms}
        super().__init__((m,c) for m,c in terms.items() if c!=(0,0))
    def __add__(self,b):
        out=dict(self)
        for k,c in P(b).items(): out[k]=add(out.get(k,(0,0)),c)
        return P(out)
    __radd__=__add__
    def __neg__(self): return self*(-1)
    def __sub__(self,b): return self+(-P(b))
    def __rsub__(self,b): return (-self)+b
    def __mul__(self,b):
        out={}
        b=P(b)
        for (i,j),v in self.items():
            for (k,l),w in b.items():
                m=i+k,j+l
                out[m]=add(out.get(m,(0,0)),mul(v,w))
        return P(out)
    __rmul__=__mul__
    def __pow__(self,n):
        assert n>=0
        out=P(1)
        if n==2:
            items=list(self.items())
            result={}
            for pos,((i,j),v) in enumerate(items):
                for (a,b),w in items[:pos]:
                    key=i+a,j+b
                    x,y=result.get(key,(0,0))
                    u,t=mul(v,w)
                    result[key]=(x+2*u,y+2*t)
                key=2*i,2*j
                result[key]=add(result.get(key,(0,0)),mul(v,v))
            return P(result)
        for _ in range(n): out=out*self
        return out

from fractions import Fraction as F
from math import prod
from functools import lru_cache



if not __debug__:
    raise RuntimeError("Run without -O")
M=10**9
import sys,json
data=json.load(open(sys.argv[1]))
weights=data['W']; r_count=len(weights)
rot=data['rot']
knots=data['P']; K=len(knots)-1
k_request=F(data['k'])
P_num,Q_den=k_request.numerator,k_request.denominator
s=10**16
delta=F(data['delta'],10**9)
assert len(weights)>0 and 0<=rot<=len(weights) and k_request>0
assert all(type(x)==int for x in weights+knots)
nodes=[F(i,10000) for i in [0, 203, 794, 1726, 2923, 4288, 5712, 7077, 8274, 9206, 9797, 10000]]
samples_data=data['rows']
def make_curve(vals):
    ordinates=[F(v,10**9) for v in vals]
    h=[v-u for u,v in zip(knots,knots[1:])]
    # Natural cubic second derivatives at the integer knots
    m=[F(0)]*(K+1)
    diag=[0]+[2*(h[j-1]+h[j]) for j in range(1,K)]+[0]
    for j in range(1,K):
        m[j]=6*((ordinates[j+1]-ordinates[j])/h[j]-(ordinates[j]-ordinates[j-1])/h[j-1])
        if j>1:
            diag[j]-=F(h[j-1]**2,diag[j-1])
            m[j]-=m[j-1]*h[j-1]/diag[j-1]
    for j in range(K-1,0,-1):
        m[j]=(m[j]-m[j+1]*h[j])/diag[j]
    controls=[]
    for j,w in enumerate(h):
        y,Y=ordinates[j],ordinates[j+1]
        a=y+(Y-y)/3-w*w*(2*m[j]+m[j+1])/18
        b=Y-(Y-y)/3-w*w*(m[j]+2*m[j+1])/18
        if j==K-1:b*=F(data['scale'],2000000)
        controls.append([round(v*10**10) for v in (y,a,b,Y)])
    return controls
def rows(row):
    u=make_curve(row[:K]+[0])
    v=make_curve([10**9]+row[K:]+[0])
    return list(zip(u,v))
table=[rows(row) for row in samples_data]
tilt=[make_curve([0]+v+[0]) for v in data['tilts']]
assert len(tilt)==2*rot and all(len(v)==K for v in tilt)
roots=P((0,1))
X=P({(1,0):(1,0)})
Y=P({(0,1):(1,0)})
def transpose(f): return P({(j,i):v for (i,j),v in f.items()})

def lagrange_basis(i):
    coeff=[F(1)]
    for j,x in enumerate(nodes):
        if i==j: continue
        a,b=-x/(nodes[i]-x),1/(nodes[i]-x)
        coeff=[a*u+b*v for u,v in zip(coeff+[0],[0]+coeff)]
    return coeff
basis=list(zip(*(lagrange_basis(i) for i in range(len(nodes)))))


def shape(z,part,r):
    width=knots[part+1]-knots[part]
    x=(knots[part]+width*z)/1000
    def val(row):
        if x==1: return F(3000*row[2],width*10**10)
        v=sum(F(c,10**10)*comb(3,i)*z**i*(1-z)**(3-i) for i,c in enumerate(row))
        return v/(1-x)
    u,v=map(val,table[r][part])
    a,b=1+((1-x)*u)**2,1+((1-x)*v)**2
    if r%r_count<rot:
        h=val(tilt[r%r_count+(r//r_count)*rot][part])
        w=1-x
        fac=1-delta*w*w
        Qh=1+(w*h)**2
        n=2*h/Qh
        fm=2*h*h/Qh
        m=1-fm*w*w
        out=[delta+fac*fm,fac*n]
        for sg in (1,-1):
            c=2*(v+sg*u)**2/(a*b)
            sin=2*(sg*v+u)*(1-sg*w*w*u*v)/(a*b)
            out.extend([delta+fac*c,fac*sin,
                delta+fac*(c+fm*(1-c*w*w)),fac*m*sin,
                fac*(1-c*w*w)*n,fac*n*sin*w])
        return out
    return (2*u*u/a+delta,2*v*v/b+delta,2*(u*u+v*v)/(a*b)+delta,4*u*v/(a*b))
def point(part,X): return knots[part]+(knots[part+1]-knots[part])*X
D=2*10**6*s
@lru_cache(None)
def channel(part,r):
    samples=[shape(z,part,r) for z in nodes]
    def interpolate(vals):
        items=[round(s*sum(v*w for v,w in zip(vals,c))) for c in basis]
        items[-1]=round(s*vals[-1])-sum(items[:-1])
        return P({(i,0):(v,0) for i,v in enumerate(items)})
    v=list(map(interpolate,zip(*samples)))
    w=1000-point(part,X)
    if r%r_count<rot:
        return [D-2*f*w**2 if j in (0,2,4,8,10) else 2000*w*f for j,f in enumerate(v)]
    f,g,h,k=v
    return D-2*f*w**2,D-2*g*w**2,D-2*h*w**2,2*k*w**2
def cp(part,r):
    v=channel(part,r)
    if r%r_count<rot:
        from itertools import combinations
        m,n=v[:2]
        for h in (2,8):
            c,s,u,g,w,y=v[h:h+6]
            Q=[[D+m+u+c,g+s,y,n+w],[g+s,D+m-u-c,n-w,y],
               [y,n-w,D-m+u-c,s-g],[n+w,y,s-g,D-m-u+c]]
            def det(a):
                if len(a)==1:return a[0][0]
                return sum(((-1)**j)*a[j][0]*det([r[1:] for r in a[:j]+a[j+1:]]) for j in range(len(a)))
            for size in range(1,5):
                for ix in combinations(range(4),size):yield det([[Q[i][j] for j in ix] for i in ix])
        return
    R,Z,Y,T=v
    for t in (1,-1):
        yield D+t*Y
        yield (D+t*Y)**2-(R+t*Z)**2-T**2

def decomposition(v):
    m,n,c,s,u,g,w,y,d,t,j,l,z,f=v
    return ([m,n,0],[n,m,0]),([j,-z,t],[-w,u,s]),[y-l,f-g,c+d]

@lru_cache(None)
def combined(part,other):
    N=2*M*D*D
    O=roots
    def inner(A,B):
        return O*(A[0]*(B[0]+B[1])+A[1]*(B[0]-B[1]))+2*A[2]*B[2]
    def bil(A,B):
        return inner(A[0],B[0])+inner(A[0],B[1])+inner(A[1],B[0])-inner(A[1],B[1])
    aff,py,xx,xz,zx,zz=[P(0) for _ in range(6)]
    for a in range(2*r_count):
        b=(a+r_count)%(2*r_count)
        w=weights[a%r_count]
        av=channel(part,a);bv=list(map(transpose,channel(other,b)))
        if a%r_count<rot:
            S,T,F=decomposition(av);s,t,f=decomposition(bv)
            py+=w*inner(F,f)
            xx+=w*bil(S,s)
            zz+=w*bil(T,t)
            xz+=w*bil(S,t)
            zx+=w*bil(T,s)
        else:
            R,Z,Y0,V=av;r,z,y,v=bv
            aff+=8*w*V*v
            py+=8*w*Y0*y
            xx+=4*w*O*R*r
            zz+=4*w*O*Z*z
            xz+=4*w*O*R*z
            zx+=4*w*O*Z*r
    return aff,py,xx,xz,zx,zz
def forms(t,part,other):
    p,q=P_num,Q_den
    h=roots-1
    def angle(x):
        return 10**6+(h*x)**2,10**6-(h*x)**2,2000*h*x
    na,ca,sa=angle(point(part,X))
    nb,cb,sb=angle(point(other,Y))
    n=na*nb
    wz=2*(ca*cb+t*sa*sb)
    wx=2*(sa*cb+t*ca*sb)
    N=2*M*D*D
    aff,py,xx,xz,zx,zz=combined(part,other)
    l0=n*(q*(aff+t*py)+8*(8*p*roots-3*q)*N)
    lz=n*(q*(xx+t*zz))-32*p*N*wz
    lx=n*(q*(zx+t*xz))-32*p*N*wx
    return l0,l0**2-lz**2-lx**2

def square(p):
    m=max(i for i,j in p)
    n=max(j for i,j in p)
    tmp=[[(0,0)]*(n+1) for _ in range(m+1)]
    for (i,j),z in p.items():
        for a in range(i,m+1):
            tmp[a][j]=add(tmp[a][j],scale(z,comb(m-i,a-i)))
    B=[[(0,0)]*(n+1) for _ in range(m+1)]
    for u in range(m+1):
        for a in range(n+1):
            for v in range(a,n+1):
                B[u][v]=add(B[u][v],scale(tmp[u][a],comb(n-a,v-a)*factorial(u)*factorial(m-u)*factorial(v)*factorial(n-v)))
    return B

def bisect(rows):
    left,right=[],[]
    for row in rows:
        lo=[]; hi=[]
        v=row
        while v:
            lo.append(scale(v[0],1<<(len(v)-1)))
            hi.append(scale(v[-1],1<<(len(v)-1)))
            v=[add(a,b) for a,b in zip(v,v[1:])]
        left.append(lo);right.append(hi[::-1])
    return left,right

def children(B):
    for a in bisect(B):
        for b in bisect(list(zip(*a))):
            yield list(zip(*b))

def check(B,budget=5):
    if all(nonnegative(v) for row in B for v in row):
        return 1,0
    # Bernstein coefficients have a common scale. One adverse term
    # (d-1,d-1) is absorbed by the geometric mean of its two neighbors.
    if len(B)==len(B[0]) and len(B)>=3 and all(nonnegative(v)
        for i,row in enumerate(B) for j,v in enumerate(row)
        if (i,j)!=(len(B)-2,len(B)-2)):
        neg=B[-2][-2]
        if all(nonnegative(add(adj,scale(neg,4))) for adj in [B[-3][-1],B[-1][-3]]):
            return 1,0
    if budget==0:
        raise ArithmeticError("negative coefficient at subdivision limit")
    out=[check(t,budget-1) for t in children(B)]
    return sum(x[0] for x in out),1+max(x[1] for x in out)

def certificate():
    assert sum(weights)==M and min(weights)>0 and len(weights)==r_count
    assert len(table)==2*r_count and all(len(v)==K and all(x[-1]==0 for x in v[-1]) for v in table)
    assert len(knots)==K+1 and knots[0]==0 and knots[-1]==1000
    assert all(x<y for x,y in zip(knots,knots[1:]))
    assert all(len(row)==2*K-1 for row in samples_data)
    job,jobs = map(int,sys.argv[2:4]) if len(sys.argv)>2 else (0,1)
    assert 0<=job<jobs
    print("worker",job,jobs)
    print("slope",P_num,Q_den)
    print("weights",weights)
    for a in range(job,K,jobs):
        for r in range(2*r_count):
            for i,poly in enumerate(cp(a,r)):
                try: check(square(poly),12)
                except ArithmeticError:
                    print("CP failed",a,r,i);raise
    print("CP passed",flush=True)
    for t in (1,-1):
        leaf=0
        depth=0
        for a in range(job,K,jobs):
            for b in range(a,K):
                for name,poly in zip(("scalar","det"),forms(t,a,b)):
                    try:
                        B=square(poly)
                        n,d=check(B,12)
                    except ArithmeticError:
                        print(t,a,b,name,"failed",flush=True);raise
                    leaf+=n
                    depth=max(depth,d)
                print(t,a,b,n,d,flush=True)
        print("passed",t,leaf,depth)

if __name__=='__main__':
    certificate()
    from decimal import Decimal as D,getcontext
    getcontext().prec=42
    print("threshold upper",2*D(2).sqrt()-D(Q_den)/(2*P_num))
