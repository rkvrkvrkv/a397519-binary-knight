"""Integer Bernstein checks for the two angular localization inequalities."""
from math import comb
if not __debug__: raise RuntimeError("Assertions required.")
# Sparse bivariate polynomials in Z[Q], Q^2=2.
class P:
    def __init__(self,a=0,b=0):
        self.c={(0,0):(a,b)} if not isinstance(a,dict) else a
    def __add__(self,o):
        c=self.c.copy()
        for t,(a,b) in elt(o).c.items():
            u,v=c.get(t,(0,0));c[t]=(a+u,b+v)
        return P(c)
    __radd__=__add__
    def __neg__(self):return P({t:(-a,-b) for t,(a,b) in self.c.items()})
    def __sub__(self,o):return self+(-o)
    def __rsub__(self,o):return o+(-self)
    def __mul__(self,o):
        c={}
        for (i,j),(a,b) in self.c.items():
            for (l,m),(r,s) in elt(o).c.items():
                t=i+l,j+m;u,v=c.get(t,(0,0))
                c[t]=(u+a*r+2*b*s,v+b*r+a*s)
        return P(c)
    __rmul__=__mul__
    def __pow__(self,n):
        assert n>=0
        return self*(self**(n-1)) if n else P(1)
def elt(x):return x if isinstance(x,P) else P(x)
def pos(a,b):
    if a>=0:return b>=0 or a*a>=2*b*b
    return b>=0 and 2*b*b>=a*a
def verify(p,n):
    # Substitute y=xv. On [0,1]^2 in (x,v) evaluate the
    # binomially scaled Bernstein coefficients at degree n on both axes.
    a=[[0]*(n+1) for _ in range(n+1)]
    b=[[0]*(n+1) for _ in range(n+1)]
    for (i,j),(u,v) in p.c.items():
        assert i+j<=n
        for l in range(i+j,n+1):
            for m in range(j,n+1):
                r=comb(n-i-j,l-i-j)*comb(n-j,m-j)
                a[l][m]+=r*u;b[l][m]+=r*v
    bad=[(i,j) for i in range(n+1) for j in range(n+1) if not pos(a[i][j],b[i][j])]
    if bad: print('failed',len(bad),bad[:10])
    assert not bad
    return (n+1)**2
Q=P(0,1);T=Q-1
x=P({(1,0):(1,0)});y=P({(0,1):(1,0)})
L=(1+x*x)*(1+y*y)
B=(1+T*T*x*x)*(1+T*T*y*y)
phi=x*x*(1-y)**2+y*y*(1-x)**2
for e in (1,-1):
    C=(1-T*T*x*x)*(1-T*T*y*y)+4*e*T*T*x*y
    S=2*T*x*(1-T*T*y*y)+2*e*T*y*(1-T*T*x*x)
    # Unital certificate times 2 L B.
    k=4+5*Q
    H=((k*Q-6-(2-Q)*phi)*L+8*e*x*y)*B
    Z=Q*(L+4*e*x*y)*B-k*C*L
    X=2*Q*(x*(1+y*y)+e*y*(1+x*x))*B-k*S*L
    print('unital',e,verify(H,12),verify(H*H-Z*Z-X*X,24))
    # Amplitude certificate times 2 L^2 B.
    U=4*x*x*(1+y*y)**2
    V=4*y*y*(1+x*x)**2
    H=2*((2+2*phi)*L*L+T*((1+e)*16*x*x*y*y-U-V))*B
    Z=T*Q*(1+e)*4*x*y*L*B-4*C*L*L
    X=T*Q*(1+e)*4*x*y*L*B-4*S*L*L
    print('amplitude',e,verify(H,16),verify(H*H-Z*Z-X*X,64))
