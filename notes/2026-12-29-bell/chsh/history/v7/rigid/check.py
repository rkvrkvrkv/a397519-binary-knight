"""Exact check of the conditional identity-replacement bound.
Run python3 check.py. Requires only NumPy. No optimization or floating point."""
import numpy as np
from math import comb, factorial
from fractions import Fraction as F
from functools import lru_cache
if not __debug__: raise RuntimeError("Enable assertions")
def vec(*a):return np.array(a,dtype=object)
def mul(*p):
    r=vec(1)
    for x in p:r=np.convolve(r,x)
    return r
def add(*p):
    r=np.zeros(max(map(len,p)),dtype=object)
    for x in p:r[:len(x)]+=x
    return r
def bern(b):
    return add(*(t*comb(5,i)*mul(*([vec(0,1)]*i+[vec(1,-1)]*(5-i))) for i,t in enumerate(b)))
def lift(center):
    # All univariate numerators over the same denominator. Valid away from v=0
    # or as a separate exact center with both perturbations set to zero.
    q=12071
    p=vec(0,5000)
    E=add(vec(q*q),mul(p,p))
    C=add(vec(q*q),-mul(p,p))
    S=2*q*p
    Z=mul(p,p) if not center else vec(1)
    a=vec(2500,429); b=vec(2500,-2500)
    gg=add(mul(a,a),mul(b,b))
    G=mul(gg,gg)
    diff=add(a,-b)
    g=add(G,-mul(diff,diff,diff,diff))
    D=2*q*100000
    A=bern([62493,60899,14111,9579,-29132,-1541])
    B=bern([32793,28462,0,0,0,0])
    O=D*mul(E,Z,G)
    c=D*mul(C,Z,G)
    s=D*mul(S,Z,G)
    f=D*mul(E,Z,g)
    L=2*q*mul(A-B,C,Z,G)
    M=add(mul(A,C,C,p,G),2*q*mul(B,S,Z,G))
    R=q*mul(B,E,E,G)
    if center:return tuple(vec(z[0]) for z in [O,c,s,f,vec(0),vec(0),vec(0)])
    return O,c,s,f,L,M,R
def outer(x,y):
    # Lift the coefficients to a fixed rectangle
    z=np.zeros((16,16),dtype=object)
    z[:len(x),:len(y)]=np.outer(x,y)
    return z
def row(X,Y,l,low):
    o,c,s,g,L,M,R=X
    oy,cy,sy=Y[:3]
    A,B=(cy,sy) if l==1 else (sy,cy)
    # eta = .46540. For a minus sector and a small opposite angle
    # retain the signed lower bound, even if negative.
    mn=add(46540*oy,100000*A)
    mp=add(46540*oy,-100000*A) if (l==-1 and low) else 0*oy
    I=outer(R,mp+mn)
    P=200000*outer(L,A)+outer(R,mp-mn)
    V=-200000*outer(M,B)
    return I,P,V
def polys(center,l,ix,iy):
    X,Y=lift(center),lift(False)
    o,c,s,g=X[:4]
    O,d,v,f=Y[:4]
    I,P,V=row(X,Y,l,iy==0)
    h,r,z=row(Y,X,l,ix==0)
    I+=h.T
    P+=(r if l==1 else z).T
    V+=(z if l==1 else r).T
    t=200000
    # t*( C + lambda*(K - I + H*(I-W/t_*)) - W/t_* )
    # C=.708, lambda=41/40, H=1957/1000.
    W1,W2=(d,v) if l==1 else (v,d)
    I+=(141600+205*957)*outer(o,O)+51250*(outer(o,O)+l*outer(g,f))
    P+=25625*outer(o+g,O+l*f)-(t+205*1957)*outer(c,W1)
    V+=25625*outer(o-g,O-l*f)-(t+205*1957)*outer(s,W2)
    if center:I,P,V=I[:1,:],P[:1,:],V[:1,:]
    return I,P,V
def square(A):
    m,n=A.shape
    B=np.zeros((2*m-1,2*n-1),dtype=object)
    for i,j in zip(*A.nonzero()):B[i:i+m,j:j+n]+=A[i,j]*A
    return B
@lru_cache(None)
def transform(d,i):
    # power coefficients -> Bernstein coefficients times d! 250^d
    l,r=[(0,149),(149,250),(0,250)][i]
    return np.array([[sum(comb(m,k)*l**(m-k)*(r-l)**k*250**(d-m)
                           *comb(j,k)*(factorial(d)//comb(d,k))
                           for k in range(min(m,j)+1)) for m in range(d+1)] for j in range(d+1)],dtype=object)
@lru_cache(None)
def left(d):
    return np.array([[comb(i,j)*2**(d-i) for j in range(d+1)] for i in range(d+1)],dtype=object)
def verify(A,d=0):
    if A.min()>=0:return 1,d
    if d>25 or min(A[0,0],A[0,-1],A[-1,0],A[-1,-1])<0:raise ValueError((d,A.shape))
    B=A.T if len(A)==1 or (d%2==0 and A.shape[1]>1) else A
    L=left(len(B)-1)
    t,u=verify((L@B).T if B is not A else L@B,d+1)
    m,n=verify((L@B[::-1]).T if B is not A else L@B[::-1],d+1)
    return t+m,max(u,n)
def run():
    assert F(24142,10000)**2 -2*F(24142,10000) < 1
    assert (1-F(46540,100000))**2*8*F(66153,100000)**2>1
    # n < 1.318 from k>.66153
    assert (1+F(41,40)*F(1957,1000))**2<8*(F(41,40)*F(66153,100000)+F(292,1000)*F(1318,1000))**2
    total=depth=0
    for center in [False,True]:
        for l in [1,-1]:
            for i in ([0] if center else ([2] if l==1 else [0,1])):
                for j in ([2] if l==1 else [0,1]):
                    I,P,V=polys(center,l,i,j)
                    for T in (I,square(I)-square(P)-square(V)):
                        m,n=T.shape
                        A=transform(m-1,i)@T@transform(n-1,j).T
                        t,d=verify(A)
                        print(center,l,i,j,m,n,t,d)
                        total+=t;depth=max(d,depth)
    print("PASS",total,"leaves, depth",depth)
if __name__=='__main__':run()
