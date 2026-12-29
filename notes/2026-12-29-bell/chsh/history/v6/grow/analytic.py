"""Independent deterministic verification, exact polynomial in rho=r^2.
No interpolation in r. Direct tensor expansion over Z[sqrt(2)]."""
from math import comb
from fractions import Fraction as F
import sys
import numpy as np
if not __debug__:raise ValueError('enable assertions')
def arr(x):return np.array(x,dtype=object)
def rt(x):return arr([2*x[1],x[0]])
def empty(*args):return np.zeros(args,dtype=object)
def times(a,b):
    # Ordinary polynomial convolution for many variables
    out=empty(*(m+n-1 for m,n in zip(a.shape,b.shape)))
    for idx,t in np.ndenumerate(a):
        if t:out[tuple(slice(i,i+n) for i,n in zip(idx,b.shape))]+=t*b
    return out
def mul(x,y):
    a,b=x;c,d=y
    return arr([times(a,c)+2*times(b,d),times(a,d)+times(b,c)])
def sq(x):
    a,b=x
    return arr([times(a,a)+2*times(b,b),2*times(a,b)])
def pair(a,b):
    return mul(a[:,:,:,None],b[:,:,None,:])
def form(U,V):
    # real polynomials U=[denominator,... numerator coeffs], V=[num const,...denominator coeffs]
    a,u=U[0],arr(U[1:])
    b,v=arr(V[1:]),arr([V[0],-V[0]])
    def sq0(z):return np.convolve(z,z)
    A=empty(2,9);A[0,0]=a*a;A[1]=sq0(u)
    Am=A.copy();Am[1]*=-1
    B=sq0(b);D=B.copy()
    B[:3]+=sq0(v);D[:3]-=sq0(v)
    def m(x,y):return arr([np.convolve(z,y) for z in x])
    N=m(A,B);s=m(Am,B);d=m(A,D);y=m(Am,D)
    h=empty(2,17)
    raw=4*a*np.convolve(u,np.convolve(v,b));h[0,:len(raw)]=raw
    def lift(x,t=[1,0,3],q=[0,0,-2]):
        return arr([m(x,arr(t)),m(x,arr(q))])
    C=lift(N,[1,0,-3],[0,0,2]);S=lift(N,[0,-2,0],[0,2,0])
    N,s,d,y,h=map(lift,[N,s,d,y,h])
    def rho(x):
        a=np.roll(x,1,axis=1)
        assert not a[:,0].any()
        return a
    def scale(p,x):
        return arr([times(arr(p)[:,None,None],v) for v in x])
    def den(x):return scale([2,4,2],x)
    def k8(x):return scale([4,8,4],x)+scale([5,6,5],rt(x))
    F=pair(N,N)
    for e in [1,-1]:
        H=k8(rt(F))+den(rho(pair(h,h))+e*pair(y,y)-3*F)
        X=rt(scale([1,2,1],pair(d,s)+e*pair(s,d)))-k8(pair(S,C)+e*pair(C,S))
        Z=rt(scale([1,2,1],pair(s,s)+e*pair(d,d)))-k8(pair(C,C)+e*pair(S,S))
        J=den(pair(h,y)+e*pair(y,h))
        det=sq(H)-sq(X)-sq(Z)-rho(sq(J))
        for x in H,det:
            assert np.array_equal(x,x.swapaxes(-1,-2))
            yield e,x
def matrix(m):return arr([[comb(m-i,j-i) if i<=j else 0 for i in range(m+1)] for j in range(m+1)])
def sign(x,y):
    if x>=0:return y>=0 or x*x>=2*y*y
    return y>=0 and 2*y*y>=x*x
def prove(w,n=0):
    a,b=w
    if all(sign(i,j) for i,j in zip(a.flat,b.flat)):return 1
    assert n<18,('failed',n)
    if n%2==0:w=w.swapaxes(1,2)
    d=w.shape[-1]-1
    M=matrix(d)*arr([2**(d-k) for k in range(d+1)])[:,None]
    return prove((w@M.T).swapaxes(1,2) if n%2==0 else w@M.T,n+1)+prove((w@M[::-1,::-1].T).swapaxes(1,2) if n%2==0 else w@M[::-1,::-1].T,n+1)
def check(U,V,R):
    for e,x in form(U,V):
        n=x.shape[1]-1;m=x.shape[2]-1
        L=matrix(n)*arr([R.numerator**i*R.denominator**(n-i) for i in range(n+1)])
        A=matrix(2*m);B=matrix(m)
        z=(L@x.reshape(2,n+1,-1)).reshape(x.shape)
        ans=[]
        for i,u in enumerate(z.swapaxes(0,1)):
            Y=empty(2,2*m+1,m+1)
            for j in range(m+1):Y[:,j:j+m+1,j]=u[:,:,j]
            try:ans.append(prove(A@Y@B.T))
            except AssertionError:print('at',n,i,e,flush=True);raise
        print('sign',e,'rho degree',n,'angular degree',m,'slices',n+1,'leaves',sum(ans),flush=True)
    print('PASS rho <=',R,'t <=',4*R/(1+R)**2,float(4*R/(1+R)**2),flush=True)
if __name__=='__main__':
    check([4,4,0,-7,0,3],[50,50,51,8,100,-50],F(9,121))
    check([1000,1000,0,-1626,0,626],[1000,1000,1027,175,2421,-2856],F(391,5000))
