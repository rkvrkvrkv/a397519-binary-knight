"""Independent v9 upper test. Needs numpy. Uses arbitrary size ints throughout.
Usage: python check.py [slope] [first_row] [last_row_exclusive].
"""
from fractions import Fraction as F
import json
from pathlib import Path
import sys
import numpy as np
from math import comb
from functools import lru_cache

if not __debug__:
    raise RuntimeError('Assertions required')
source = json.loads((Path(__file__).parent/'final.json').read_text())
P, B, W = source['P'],source['B'],source['W']
k0 = F(source['k'])
assert k0 == F(66158055,10**8)
Psize, M, N = 25, 10**6, 32
assert len(P)==Psize+1 and P[0]==0 and P[-1]==M
assert all(type(x) is int for x in P+W+[B])
assert all(u<v for u,v in zip(P,P[1:]))
assert len(W)==5 and min(W+[B])>0
WW=W*2
raw = np.asarray(source['rows'],dtype=object)
assert raw.shape==(Psize,56,16) and all(type(v) is int for v in raw.flat)

# Degree n power to coefficients in u^i (1-u)^(n-i), without binomial factors
def bern(n):
    return np.array([[comb(n-j,i-j) if i>=j else 0 for j in range(n+1)] for i in range(n+1)],dtype=object)

def strict(p, center):
    # Positive on the closed interval, allowing a zero at left only if center
    def test(b, allow0, depth):
        assert (b[0]>0 or (b[0]==0 and allow0)) and b[-1]>0 and depth<24
        if min(b)>=0: return 1
        L=[]; R=[]
        while b:
            L.append(b[0]<<(len(b)-1)); R.append(b[-1]<<(len(b)-1))
            b=[x+y for x,y in zip(b,b[1:])]
        return test(L,allow0,depth+1)+test(R[::-1],False,depth+1)
    n=len(p)-1
    # de Casteljau uses normalized coefficients. Use one common multiple.
    import math
    denom=math.factorial(n)
    b=[v*(denom//comb(n,i)) for i,v in enumerate(bern(n)@p)]
    return test(b,center,0)

def padconst(c,n):
    y=np.zeros(n,dtype=object); y[0]=c
    return y
def prod(a,b):
    # ascending power basis
    y=np.zeros(len(a)+len(b)-1,dtype=object)
    for i,x in enumerate(a): y[i:i+len(b)]+=x*b
    return y
def one_side(i):
    # d, y, S0, S1, D0, D1. All vectors in physical coordinates. Scale 2 B^2.
    a=raw[i]; center=i==Psize-1
    A=np.zeros((10,6,3,31),dtype=object)
    count=0
    for j in range(8):
        which=[0,1,5,6][j//2]
        f=j%2
        q=a[4*j:4*j+4]
        if center: assert q[:,0].tolist()==[B,0,0,0]
        u,*v=q
        ss=sum(prod(x,x) for x in v)
        count+=strict(padconst(B*B,31)-prod(u,u)-ss,center)
        # R = (u^2 - v.v)I + 2vv^T + 2u [v]_x .
        H=np.empty((3,3,31),dtype=object)
        for t in range(3):
            for m in range(3):
                term=2*prod(v[t],v[m])
                if t==m: term+=prod(u,u)-ss
                else: term+= (2 if (t-m)%3==1 else -2)*prod(u,v[3-m-t])
                H[t,m]=term
        if f: H=H[[1,0,2]]
        A[which,1]+=H[:,2]
        A[which,2+f]=2*H[:,0]
        A[which,5-f]=2*H[:,1]
    for j,which in enumerate([2,3,4,7,8,9]):
        s,v,y,h=a[32+4*j:36+4*j]
        if center: assert [s[0],v[0],y[0],h[0]]==[B,B,B,0]
        for sg in (-1,1):
            t=padconst(B,16)+sg*y
            r=s+sg*v
            count+=strict(t,center)
            count+=strict(prod(t,t)-prod(r,r)-prod(h,h),center)
        A[which,0,2,:16]=2*B*h
        A[which,1,2,:16]=2*B*y
        for f in (0,1):
            A[which,2+f,f,:16]=2*B*s
            A[which,4+f,f,:16]=2*B*v
    # cos a, sin a via tan(a/2)=(sqrt 2-1) p/M, increasing u moves left
    p=np.asarray([P[i+1],P[i]-P[i+1]],dtype=object)
    zz=prod(p,p)
    mm=padconst(M*M,3)
    ss=np.asarray([*p,0],dtype=object)*(2*M)
    den=np.stack([mm+3*zz,-2*zz])
    co=np.stack([mm-3*zz,2*zz])
    si=np.stack([-ss,ss])
    return A,den,co,si,count

# Quadratic field stored by its rational and radical components, first axis
def tensor(a,b):
    return np.stack([np.outer(a[0],b[0])+2*np.outer(a[1],b[1]),
                     np.outer(a[0],b[1])+np.outer(a[1],b[0])])
def rt(a):
    return np.stack([2*a[1],a[0]])

def coefficients(U,V,k):
    A,Da,ca,sa,_=U; B0,Db,cb,sb,_=V
    C=B0[[5,6,7,8,9,0,1,2,3,4]]
    # Direct weighted pairing by 2O. The two planar columns pick up sqrt(2).
    def bil(x,y):
        a,b,c=x.transpose(1,2,0)
        u,v,w=y.transpose(1,2,0)
        return np.stack([(c*WW)@(2*w.T),((a+b)*WW)@u.T+((a-b)*WW)@v.T])
    def had(r,s):
        return bil(A[:,r]+A[:,r+1],C[:,s])+bil(A[:,r]-A[:,r+1],C[:,s+1])
    D=tensor(Da,Db)
    # Weighted numerators with denominator 8 (2B^2)^2 sum WW
    dd=4*bil(A[:,0],C[:,0]); yy=4*bil(A[:,1],C[:,1])
    H,J=had(2,2),had(4,4)
    L,R=had(4,2),had(2,4)
    def lift(x,y):
        # x multiplies D; y is already over D
        z=np.zeros((2,33,33),dtype=object)
        z[:,:3,:3]=y*(8*(2*B*B)**2*sum(WW))
        rx=rt(x)
        for i in range(3):
            for j in range(3): z[:,i:i+31,j:j+31]+=x*D[0,i,j]+rx*D[1,i,j]
        return z
    d,m=k.denominator,k.numerator
    for e in (+1,-1):
        h=lift(d*(dd+e*yy),8*m*rt(D)-3*d*D)
        z=lift(d*(H+e*J),-8*m*(tensor(ca,cb)+e*tensor(sa,sb)))
        x=lift(d*(L+e*R),-8*m*(tensor(sa,cb)+e*tensor(ca,sb)))
        yield np.concatenate([h,z,x])

def ge(a,b):
    if b<0:return a>=0 and a*a>=2*b*b
    return a>=0 or a*a<=2*b*b
def valid(a,b,c,d,e,f):
    return ge(a,b) and ge(a*a-c*c-e*e+2*(b*b-d*d-f*f),2*(a*b-c*d-e*f))
T=bern(N)
# Split u into u/2 or (u+1)/2. Unnormalized Bernstein coefficients multiplied by 2^N.
Left=np.array([[(1<<(N-i))*comb(N-j,i-j) if i>=j else 0 for j in range(N+1)] for i in range(N+1)],dtype=object)
Right=Left[::-1,::-1].copy()
def split(b):
    ans=np.empty((2,6,33,33),dtype=object)
    for j,D in enumerate((Left,Right)):
        for t in range(33):
            sl=slice(0,t+1) if j==0 else slice(t,33)
            ans[j,:,:,t]=b[:,:,sl]@D[t,sl]
    return ans
def check(b,r=0):
    if all(valid(*v) for v in zip(*(y.flat for y in b))): return (1,r)
    if r>=36 or not all(valid(*b[:,i,j]) for i in (0,32) for j in (0,32)):
        raise ArithmeticError('cannot certify',r)
    l,h=split(b)
    a,c=check(l.transpose(0,2,1),r+1); d,f=check(h.transpose(0,2,1),r+1)
    return (a+d,max(c,f))

def transform_and_test(p):return check(T@p@T.T)
def main():
    k=F(sys.argv[1]) if len(sys.argv)>1 else k0
    start=int(sys.argv[2]) if len(sys.argv)>2 else 0
    end=int(sys.argv[3]) if len(sys.argv)>3 else Psize
    assert 0<k<=k0 and 0<=start<end<=Psize
    data=[one_side(i) for i in range(Psize)]
    print('Strict CP away from center, polynomials',32*len(data),'leaves',sum(item[-1] for item in data),flush=True)
    total=leaves=depth=0
    for i in range(start,end):
        for j in range(i,Psize):
            for s,p in enumerate(coefficients(data[i],data[j],k)):
                assert all(type(v) is int for v in p.flat)
                try: a,b=transform_and_test(p)
                except ArithmeticError:
                    print('Failed',i,j,1-2*s,flush=True)
                    raise
                leaves+=a; depth=max(depth,b); total+=1
        print('row',i,'sectors',total,'leaves',leaves,'depth',depth,flush=True)
    if start==0 and end==Psize:
        assert total==650
        print('PASS slope',k)
        # Rational crossing ceil, proved by squaring (both sides positive).
        import math
        L=10**14
        r=(2*math.isqrt(2*10**60)*L//10**30-int(L/(2*k)))
        while (F(r,L)+1/(2*k))**2<=8:r+=1
        assert (F(r-1,L)+1/(2*k))**2 < 8 < (F(r,L)+1/(2*k))**2
        print('Strict crossing upper * 10^14:',r)
if __name__=='__main__':main()
