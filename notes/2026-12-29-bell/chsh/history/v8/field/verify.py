"""Exact certificate for active plus arms. Run python3 verify.py (NumPy)."""
from math import comb
from fractions import Fraction as F
from functools import lru_cache
import numpy as np
if not __debug__:raise RuntimeError("enable asserts")
scale=10**6
# Bernstein controls, inclusive, denominator 10^6
alpha=[172003,136978,20941,33178,9]
radius=[86479,58022,4,0,0]
params=[
 [0,7,70703,142178,284625,161594,271128],
 [378191,338714,385858,429112,373799,618771,375471],
 [0,0,91112,275783,432725,609127,999996],
 [378335,369348,469498,564680,628060,881853,999994]]
def vec(a):return np.array(a,dtype=object)
def mul(*a):
    out=vec([1])
    for b in a:out=np.convolve(out,b)
    return out
def coeff(b):return vec([comb(len(b)-1,i)*x for i,x in enumerate(b)])
def one(n):return coeff([1]*(n+1))
def lift(center):
    # In homogeneous Bernstein basis v^i(1-v)^(n-i).
    if center:
        z=vec([0]);o=vec([1])
        return [o,o,z,z,z,z,[(o,o,o,z)]*2]
    p=vec([0,5000]);q=12071
    E=q*q*one(2)+mul(p,p)
    C=q*q*one(2)-mul(p,p)
    S=2*q*mul(p,one(1))
    Z=mul(p,p)
    A=coeff(alpha);B=coeff(radius)
    H=[coeff(b) for b in params];D=scale*one(len(H[0])-1)
    G=[mul(D,D)+mul(h,h) for h in H]
    a=[mul(D,D)-mul(h,h) for h in H];b=[2*mul(D,h) for h in H]
    W=mul(*G)
    m=2*q*scale
    O=m*mul(E,Z,W,one(4))
    c=m*mul(C,Z,W,one(4))
    s=m*mul(S,Z,W,one(4))
    L=2*q*mul(A-B,C,Z,W)
    M=mul(A,C,C,p,W)
    # p has degree one. Cleared numerator C^2*p has degree five though
    # p^2*E has degree four. Elevate every other term by one degree.
    M+=2*q*mul(B,S,Z,W,one(1))
    R=q*mul(B,E,E,W)
    pairs=[]
    for i in range(2):
        j=i+2
        w=m*mul(E,Z,one(5),G[1-i],G[3-i])
        pairs.append((mul(w,a[i],G[j]),mul(w,G[i],a[j]),mul(w,a[i],a[j]),mul(w,b[i],b[j])))
    return [mul(O,one(1)),mul(c,one(1)),mul(s,one(1)),mul(L,one(1)),M,mul(R,one(1)),pairs]
def row(X,Y,sign,low):
    o,c,s,L,M,R=X[:6]
    oy,cy,sy=Y[:3]
    A,B=(cy,sy) if sign==1 else (sy,cy)
    neg=465400*oy+scale*A
    pos=465400*oy-scale*A if sign==-1 and low else 0*oy
    return [[(1,R,pos+neg)],[(2*scale,L,A),(1,R,pos-neg)],[(-2*scale,M,B)]]
def parts(center,sign,lowx,lowy,gap=3,penalty=0):
    X,Y=lift(center),lift(False)
    o,c,s=X[:3];O,d,v=Y[:3]
    I,P,T=row(X,Y,sign,lowy)
    h,r,t=row(Y,X,sign,lowx)
    def transpose(terms):return [(k,b,a) for k,a,b in terms]
    I+=transpose(h);P+=transpose(r if sign==1 else t);T+=transpose(t if sign==1 else r)
    # scale by 2*10^6
    I.append((2*(1871100-750000-gap+penalty),o,O))
    P.append((-2*1871100,c,d if sign==1 else v))
    T.append((-2*1871100,s,v if sign==1 else d))
    for (a,b,y,h),(g,f,Y1,H) in zip(X[6],Y[6]):
        I.extend([(250000*sign,y,Y1),(250000,h,H)])
        P.append((125000,a+b,g+sign*f))
        T.append((125000,a-b,g-sign*f))
    return I,P,T
def tensor(terms):
    U=0
    for k,a,b in terms:U=U+np.outer(k*a,b)
    return U
def prodterms(U,sgn):
    for i,(k,a,b) in enumerate(U):
        for j,(h,c,d) in enumerate(U[:i+1]):
            yield (sgn*k*h*(1 if j==i else 2),mul(a,c),mul(b,d))
def build(center,sign,lowx,lowy,gap=3,penalty=0):
    I,P,T=parts(center,sign,lowx,lowy,gap,penalty)
    H=tensor(I)
    det=tensor(prodterms(I,1))+tensor(prodterms(P,-1))+tensor(prodterms(T,-1))
    return H,det
@lru_cache(None)
def left(d,num,den):
    # substitute x = (num/den)*y, clearing den^d
    return np.array([[num**j*comb(d-j,i-j)*(den-num)**(i-j)*den**(d-i) if j<=i else 0 for j in range(d+1)] for i in range(d+1)],dtype=object)
def cut(A,i,axis):
    if i is None or A.shape[axis]==1:return A
    z=A.T if axis else A
    num,den,rev=i
    if rev:z=z[::-1]
    z=left(len(z)-1,num,den)@z
    if rev:z=z[::-1]
    return z.T if axis else z
def positive(A,depth=0,trail=()):
    if A.min()>=0:return 1,depth
    if depth>24 or min(A[0,0],A[0,-1],A[-1,0],A[-1,-1])<0:raise ValueError((depth,trail))
    axis=(depth%2) if len(A)>1 else 1
    u,a=positive(cut(A,(1,2,False),axis),depth+1,trail+(0,))
    v,b=positive(cut(A,(1,2,True),axis),depth+1,trail+(1,))
    return u+v,max(a,b)
def run():
    assert F("2.4142")**2-2*F("2.4142")<1
    assert F("1.87110")*(1-F(".4654"))>1
    u=F(".596")/F("2.4142")
    assert 2*u/(1+u*u)<F(".4654")
    assert all(0<=x<=scale for a in params for x in a)
    assert min(radius)>=0
    splits=[(149,250,False),(101,250,True)]
    blocks=[(True,1,None,(1,10000,True),0),(True,1,None,(9999,10000,False),300000),(True,-1,None,splits[0],0),(True,-1,None,splits[1],0),(False,1,None,None,0)]
    blocks.extend((False,-1,x,y,0) for i,x in enumerate(splits) for y in splits[i:])
    total=depth=0
    for center,sign,x,y,penalty in blocks:
        print('testing',center,sign,x,y,penalty,flush=True)
        for poly in build(center,sign,x==splits[0],y==splits[0],3,penalty):
            A=cut(cut(poly,x,0),y,1)
            count,d=positive(A)
            print(A.shape,count,d,flush=True)
            total+=count;depth=max(depth,d)
    print("PASS",total,"leaves",depth,"maximum depth")
if __name__=='__main__':run()
