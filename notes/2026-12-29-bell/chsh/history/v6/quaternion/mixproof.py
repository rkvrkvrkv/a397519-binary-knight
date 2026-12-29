"""Reconstruct the physical polynomial on every patch pair from raw powers.
Compare all coefficients of both sectors and both conjugates to the data
actually passed into the reference subdivision. CP and cost are retested
by a separate univariate Bernstein procedure."""
from pathlib import Path
import numpy as np
from math import comb
from fractions import Fraction
import sys,json,time
src=Path(__file__).resolve().parents[2]/'quat'/'audit'
sys.path.insert(0,str(src))
from cones import tree,corner
import multiprocessing as mp
if not __debug__:raise ValueError('enable assertions')
def arr(x):return np.array(x,dtype=object)
def zero(*shape):return np.zeros(shape,dtype=object)
def prod(x,y):return np.convolve(x,y)
def uni(a):
    n=len(a)-1
    # True Bernstein coefficients, scaled by n!
    import math
    b=[sum(a[i]*comb(j,i)*(math.factorial(n)//comb(n,i)) for i in range(j+1)) for j in range(n+1)]
    def test(b,depth):
        if min(b)>=0:return 1
        assert depth<22 and min(b[0],b[-1])>=0
        left=[];right=[]
        for i in range(n+1):
            left.append(b[0]<<(n-i));right.append(b[-1]<<(n-i))
            b=[u+v for u,v in zip(b,b[1:])]
        return test(left,depth+1)+test(right[::-1],depth+1)
    return test(b,0)
def rot(q,B):
    # i-th vector column = (w²-|v|²)e_i + 2 v_i v + 2w(v cross e_i)
    ss=[prod(z,z) for z in q]
    rad=-sum(ss);rad[0]+=B**2
    count=uni(rad)
    A=zero(3,3,len(rad));v=q[1:]
    for i in range(3):
        A[i,i]=ss[0]-sum(ss[1:])
        for j in range(3):
            A[j,i]+=2*prod(v[i],v[j])
            if j!=i:A[j,i]+=2*(1 if (j-i)%3==1 else -1)*prod(q[0],v[3-i-j])
    return A,count
def local(data,j):
    B=data['B'];W=data['W']*2;D=arr(data['rows'][j]);m=D.shape[1]-1
    out=zero(10,8,2*m+1,3)
    count=0
    for i,t in enumerate((0,1,5,6)):
        for f in (0,1):
            M,cnt=rot(D[8*i+4*f:8*i+4*f+4],B);count+=cnt
            if f:M=M[[1,0,2]][:,[1,0,2]]
            out[t,f]=M[:,f].T
            out[t,3-f]=M[:,1-f].T
            out[t,4]+=M[:,2].T
    for i,t in enumerate((2,3,4,7,8,9)):
        s,u,y,h=D[32+4*i:36+4*i]
        for e in [-1,1]:
            a=e*y;a[0]+=B;b=s+e*u
            count+=uni(a)+uni(prod(a,a)-prod(b,b)-prod(h,h))
        for f in (0,1):
            out[t,f,:m+1,f]=s*B;out[t,2+f,:m+1,f]=u*B
        out[t,4,:m+1,2]=2*y*B;out[t,5,:m+1,2]=h*B
    budget=Fraction(data.get('cap','0.3435036'))
    co=-budget.denominator*sum(w*prod(d,d) for w,d in zip(W,out[:,5,:,2]))
    co[0]+=sum(W)*B**4*budget.numerator
    count+=uni(co)
    p=data['P'];v=arr([p[j+1],p[j]-p[j+1]])
    x=prod(v,v);u=arr([10**12,0,0]);w=arr([*v,0])*2000000
    return out,arr([u+3*x,-2*x]),arr([u-3*x,2*x]),arr([-w,w]),count
def outer(u,v):return arr([np.outer(u[0],v[0])+2*np.outer(u[1],v[1]),np.outer(u[0],v[1])+np.outer(u[1],v[0])])
def sqrt2(x):return arr([2*x[1],x[0]])
def blocks(item):
    file,worker,nproc=item
    start=time.time()
    data=json.loads(file.read_text())
    W=arr(data['W']*2)
    if 'cap' in data:
        t=Fraction(data['cap']);d=2*t.denominator
        k8=lambda z:2*d*z+(2*d+t.denominator-t.numerator)*sqrt2(z)
    else:
        f=Fraction(data['k']);d=f.denominator
        k8=lambda z:8*f.numerator*z
    L=[local(data,i) for i in range(len(data['rows']))]
    print(file.name,'independent CP and cost leaves',sum(a[-1] for a in L),flush=True)
    n=L[0][0].shape[2]+1
    C=arr([[comb(n-i,j-i) if i<=j else 0 for i in range(n+1)] for j in range(n+1)])
    const=8*sum(W)*data['B']**4
    leaves=0
    assert len(W)==10 and min(W)>0 and data["B"]>0
    assert data["P"][0]==0 and data["P"][-1]==10**6 and all(v>u for u,v in zip(data["P"],data["P"][1:]))
    assert "cap" in data
    tested=0
    for i,(A,an,ac,as_,_) in enumerate(L):
        for j in range(i,len(L)):
            if ((i+j)*111+i)%nproc!=worker:continue
            B,bn,bc,bs,_=L[j]
            B=np.roll(B,5,axis=0)
            den=outer(an,bn)
            def pad(Z):
                res=zero(2,n+1,n+1);res[:,:3,:3]=Z;return res
            def lift(U):
                m=n-1;Y=zero(2,n+1,n+1)
                for l in range(3):
                    for h in range(3):
                        x,y=den[:,l,h]
                        Y[0,l:l+m,h:h+m]+=x*U[0]+2*y*U[1]
                        Y[1,l:l+m,h:h+m]+=x*U[1]+y*U[0]
                return d*Y
            def pair(F,G):
                # sum of weighted F^T (2 O) G
                u,v,h=F.transpose(2,1,0);a,b,g=G.transpose(2,1,0)
                return arr([2*(h*W)@g.T,(u*W)@(a+b).T+(v*W)@(a-b).T])
            def gam(i,j):
                return pair(A[:,i],B[:,j]+B[:,j+1])+pair(A[:,i+1],B[:,j]-B[:,j+1])
            base=4*pair(A[:,5],B[:,5]);Y=pair(A[:,4],B[:,4])
            Z0,Z1,X0,X1=[gam(r,s) for r,s in [(0,0),(2,2),(2,0),(0,2)]]
            for e in (-1,1):
                H=const*pad(k8(sqrt2(den))-3*d*den)+lift(base+e*Y)
                Z=lift(Z0+e*Z1)-const*pad(k8(outer(ac,bc)+e*outer(as_,bs)))
                X=lift(X0+e*X1)-const*pad(k8(outer(as_,bc)+e*outer(ac,bs)))
                power=arr([H,Z,X])
                yield (i,j,e),C,power,const*d
def run(item):
    w,n=item
    a=src/'cap.json'
    b=Path(__file__).parent.parent/'grow'/'strict300'/'cap.json'
    u,v=[json.loads(f.read_text()) for f in (a,b)]
    assert u['P']==v['P'] and len(u['P'])==25
    assert (Fraction(u['cap'])+4*Fraction(v['cap']))/5==Fraction(2139,6250)
    count=leaves=0
    for (idx,C,F,r),(idy,D,G,s) in zip(blocks((a,w,n)),blocks((b,w,n)),strict=True):
        assert idx==idy and np.array_equal(C,D)
        rat=Fraction(int(s),4*int(r))
        R=F*rat.numerator+G*rat.denominator
        leaves+=corner(R) if idx[:2]==(0,0) else tree(C@R@C.T)
        count+=1
    print(w,count,leaves,flush=True)
    return count,leaves
if __name__=="__main__":
    n=int(sys.argv[1]) if len(sys.argv)>1 else 4
    with mp.Pool(n) as pool:
        parts=pool.map(run,[(w,n) for w in range(n)])
        assert sum(v[0] for v in parts)==600
        print("PASS 600 sector tiles for t=.34224",sum(v[1] for v in parts),"leaves",flush=True)
