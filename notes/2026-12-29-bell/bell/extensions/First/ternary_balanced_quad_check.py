#!/usr/bin/env python3
"""Additional checks for the quadratic ternary estimate.

Put ternary_balanced_check.py beside this script.
python3 ternary_balanced_quad_check.py
    checks the two level tables exactly using only Python.
OPENBLAS_NUM_THREADS=1 python3 ternary_balanced_quad_check.py --matrices 10
    adds floating-point checks of projection transport, Euler
    cancellation, and the weighted trace identity. Requires NumPy.
These are finite audits. The proof for all dimensions is analytic.
"""
import argparse
from ternary_balanced_check import (I, bases, parameters, adjusted, seeds,
                                     sizes, numerators, coeffs)

def xyz(h):
    return tuple((a-h)%3 for a in I)

def arith(nmax):
    coeff=[]
    for h in range(1,7):
        x,y,z=xyz(h)
        u,v,l=bases[h]
        d1=u[x]-v[z]+u[z]
        d2=v[x]-v[z]
        coeff.append((d1,d2))
    assert coeff==[(6,1),(5,4),(6,6),(5,1),(6,4),(5,6)]
    assert sum(3*(4*a-b) for a,b in coeff)==6*55
    print("Transfer numerators with denominator 55:",[3*(4*a-b) for a,b in coeff])
    for n in range(2,nmax+1):
        m=max(2,n-1)
        k=2*n-1
        x,y,z=xyz(k)
        u,v,l=parameters(n,k)
        assert u[y]+v[z]==l+1
        costs=[(i,a,s) for i,a,s in [(x,1,0),(x,2,0),(y,0,1),(y,2,1),
                                      (z,1,2),(z,0,2)]]
        w=[(0,a,b) for a,b in zip(u,v)]
        linear=tuple(3*(w[i][a]-w[i][s])-11*n*m*(a-s) for i,a,s in costs)
        expected=[
            (6*m-3,6*m-3,-3*m,6*m,12*m,6*m-3),
            (13*m,5*m,5*m,7*m-3,5*m-3,-2*m-3),
            (14*m-3,13*m,-2*m-3,-m-3,4*m,5*m),
        ]
        assert expected[n%3]==linear
    print("Charge table verified for ranks 2 through",nmax)

def run_matrices(nmax):
    import numpy as np
    from numpy.linalg import norm,eigh,eigvalsh
    rng=np.random.default_rng(42)
    maxerr=0.
    def check(A,B=0.):
        nonlocal maxerr
        err=norm(A-B)/(1+norm(A)+norm(B))
        maxerr=max(float(err),maxerr)
        assert err<1.e-7,err
    def ptr(X,m):
        d=X.shape[0]//m
        return np.einsum("iaja->ij",X.reshape((d,m,d,m)))
    def level(P,n,h):
        x,y,z=xyz(h)
        u,v,l=parameters(n,h)
        d=P.shape[-1]
        A,B,C=P[x,0],P[y,1],P[z,2]
        eye=np.eye(d)
        V=v[z]*eye-u[z]*P[z,1]-v[z]*P[z,2]
        U=u[x]*P[x,1]+v[x]*P[x,2]
        check((V-U)@B,B) # parameters scaled, t now equals one
        check(B@(V@V)@B,B@(U+eye)@(U+eye)@B)
        d1=v[z]-u[z];d2=v[z]
        f=(U+eye)@((d1+d2-1)*eye-U)/(d1*d2)
        check(B@(eye-C)@B,B@f@B)
        angle=lambda J: eigvalsh(J)[::-1]
        rho=(l-u[y])*(l-v[z])/(u[y]*v[z])
        return angle(B@A@B),angle(B@C@B),rho
    def solve(n,j):
        name,h0,word=seeds[j]
        P=[[np.eye(1,int(a==x)) for a in I] for x in word]
        k=2*n-1
        prev=None
        for h in range(h0,k+1):
            u,v,l=adjusted(n,h,j)
            d=P[0][0].shape[0]
            Q=np.array([[a@a.T for a in row] for row in P])
            check(sum(u[i]*Q[i,1]+v[i]*Q[i,2] for i in I),l*np.eye(d))
            if j==0 and h>=1:
                ab,bc,rho=level(Q,n,h)
                if prev is not None:
                    check(bc,rho*np.pad(prev,(0,len(bc)-len(prev))))
                prev=ab
            if h==k:break
            L=sum(v)-l
            V=np.column_stack([np.sqrt((v[i]-a*u[i])/L)*P[i][a]
                              for i in I for a in (0,1) if P[i][a].shape[1]])
            check(V@V.T,np.eye(d))
            J=np.linalg.qr(V.T,mode="complete")[0][:,d:].T
            dd=J.shape[0]
            ip=0;out=[]
            for i in I:
                U=[]
                for a in (0,1):
                    k0=P[i][a].shape[1]
                    if k0:
                        U.append(J[:,ip:ip+k0]/np.sqrt(1-(v[i]-a*u[i])/L))
                    else: U.append(np.zeros((dd,0)))
                    ip+=k0
                H=np.column_stack(U)
                check(H.T@H,np.eye(H.shape[1]))
                U0=np.linalg.qr(H,mode="complete")[0][:,H.shape[1]:]
                out.append([U0]+U)
            P=out
        assert Q.shape[-1]==sizes(n)[j]
        return Q

    def rows(Q,R,t,sgn,is_target):
        n=Q.shape[-1];m=R.shape[-1]
        eye=np.eye(n*m)
        blocks=[(i,a,c,abs(t[i,a]-t[i,c]),np.kron(Q[i,a],R[i,c]))
                for i,a,c in np.ndindex(3,3,3) if sgn*(a-c)>0]
        D=sum(h*P for i,a,c,h,P in blocks)
        val,U=eigh(D)
        rank=int(is_target)
        assert val[rank]>1.e-11
        if rank:assert abs(val[0])<1.e-10
        g=(U[:,rank:]/val[rank:])@U[:,rank:].T
        M=np.zeros_like(Q[:,0])
        for i,a,c,h,P in blocks:
            check(h*P@g@P,P)
            B=ptr(h*P@g@(P-eye),m)
            check(B,Q[i,a]@B)
            check(B@Q[i,a])
            for b in I:
                if sgn*(b-a)>0:check(B@Q[i,b])
            M[i]+=B
        check(M.sum(axis=0),M.sum(axis=0).T)
        return D,M

    def trace(n):
        d=4
        def unitary_random(k):
            return np.linalg.qr(rng.normal(size=(k,k))+1j*rng.normal(size=(k,k)))[0]
        def selfadjoint(k,x):
            U=unitary_random(k)
            return (U*x)@U.conj().T
        Z=selfadjoint(d,rng.random(d))
        G=selfadjoint(d*n,rng.random(d*n))
        W=np.kron(Z,np.eye(n))
        Zp=np.kron(np.eye(n),W)
        V=np.sqrt(n)*np.vstack([G[:,a::n] for a in range(n)])
        T=V.conj().T@V
        D0=np.eye(d)-2*np.linalg.inv(np.eye(d)+T)
        U=2*V@np.linalg.inv(np.eye(d)+T)
        check(U.conj().T@U+D0@D0,np.eye(d))
        VV=V@V.conj().T
        check(np.einsum("aiaj->ij",VV.reshape(n,d*n,n,d*n))/n,G@G)
        f=VV-2*np.eye(n*n*d)+2*np.linalg.inv(np.eye(n*n*d)+VV)
        check(f,V@D0@V.conj().T)
        entries=V.reshape(n,d,n,d).transpose(0,2,1,3).reshape(n*n,d,d)
        Z2=Z@Z
        v=sum(np.trace((Z2@x.conj().T-x.conj().T@Z2)@x@D0) for x in entries)
        check(np.trace(Z2@T@D0)-np.trace(Zp@Zp@f),v)
    for n in range(2,nmax+1):
        u,v,l=parameters(n,2*n-1)
        t=np.column_stack([np.zeros(3),u,v])/max(v)
        Q,*R=[solve(n,j) for j in range(len(seeds))]
        M=[rows(Q,A,t,1 if a<0 else -1,False)[1] for A,a
           in zip(R,numerators(n)[1:])]
        for sgn in (1,-1):
            D,M0=rows(Q,Q,t,sgn,True)
            total=M0+sum(h*X/n for h,X in zip(coeffs(n,sgn==1),M))
            check(total+total.transpose(0,2,1))
            check(total.sum(axis=0))
        trace(n)
        print("n =",n,"target n² gap %.7f"%(n*n*eigvalsh(2*D)[1]),flush=True)
    print("Maximum normalized matrix residual %.4g"%maxerr)

if __name__=="__main__":
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument("--through",type=int,default=1024)
    args.add_argument("--matrices",type=int,default=0)
    pars=args.parse_args()
    arith(pars.through)
    if pars.matrices:run_matrices(pars.matrices)
    print("PASS")

