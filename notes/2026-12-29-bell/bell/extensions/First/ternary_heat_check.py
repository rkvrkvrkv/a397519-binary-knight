#!/usr/bin/env python3
"""Numerical cross-check of the graph-energy and heat bounds.

Use Python 3 and NumPy. Run next to ternary_balanced_check.py.
The default test covers n=2,...,12. This is a finite diagnostic.
The proof of all uniform estimates in the manuscript is independent.
"""
import sys
import numpy as np
from numpy.linalg import norm, eigvalsh
try:
    from ternary_endpoint_check import I, seeds, adjusted, parameters, sizes
except ImportError:
    from ternary_balanced_check import I, seeds, adjusted, parameters, sizes

if not __debug__:
    raise RuntimeError("Enable assertions for the test")

rng=np.random.default_rng(20261227)
errors=[]
def check(A,B):
    e=norm(A-B)/(1+norm(B))
    assert e<1.e-7,e
    errors.append(e)

def params(n,h,idx):
    u,v,l=adjusted(n,h,idx)
    scale=max(2,n-1)*sizes(n)[idx]
    return np.array(u)/scale,np.array(v)/scale,l/scale

def complement(A):
    check(A@A.T,np.eye(len(A)))
    return np.linalg.qr(A.T,mode="complete")[0][:,len(A):].T

def solve(n,idx):
    """Build orthonormal bases for each outcome by the forward recurrence."""
    name,h0,word=seeds[idx]
    P=[[np.eye(1,int(a==x)) for a in I] for x in word]
    for h in range(h0,2*n-1):
        u,v,l=params(n,h,idx)
        L=sum(v)-l
        A=np.column_stack([np.sqrt((v[i]-a*u[i])/L)*P[i][a]
                           for i in I for a in (0,1) if P[i][a].shape[1]])
        J=complement(A)
        ip=0;out=[]
        for i in I:
            U=[]
            for a in (0,1):
                k0=P[i][a].shape[1]
                if k0:
                    U.append(J[:,ip:ip+k0]/np.sqrt(1-(v[i]-a*u[i])/L))
                else: U.append(np.zeros((len(J),0)))
                ip+=k0
            B=np.column_stack(U)
            out.append([complement(B.T).T]+U)
        P=out
    assert len(P[0][0])==sizes(n)[idx]
    return P

def graph(P,n,idx):
    u,v,l=params(n,2*n-1,idx)
    E={}
    for i,(_,X,Y) in enumerate(P):
        E[0,i+4]=np.column_stack([X*np.sqrt(u[i]),Y*np.sqrt(v[i])])
        E[i+1,i+4]=np.eye(X.shape[1],E[0,i+4].shape[1])*np.sqrt(v[i]-u[i])
    return E,np.array([l,*(v-u),*v])

def random_matrix(m):
    return rng.standard_normal((m,m))+1j*rng.standard_normal((m,m))

def hermitian(m):
    X=random_matrix(m)
    return (X+X.conj().T)/2

def energy(E,X):
    return sum(norm(X[p]@a-a@X[q])**2 for (p,q),a in E.items())

def check_marks(E,m):
    for edges in (E,{(q,p):a.T for (p,q),a in E.items()}):
        for p in set(p for p,q in edges):
            S=sum(a@a.T for (i,j),a in edges.items() if i==p)
            check(S,m[p]*np.eye(len(S)))

def step(E,m,X):
    """One color is changed. Inputs appear as the first edge indices."""
    check_marks(E,m)
    F,Y={},X.copy()
    mm=m.copy()
    for q in set(q for p,q in E):
        mm[q]=sum(m[p] for p,i in E if i==q)-m[q]
    b=0
    before=energy(E,X)
    incident=incident2=0
    for p in set(p for p,q in E):
        adj=[q for i,q in E if i==p]
        V=np.column_stack([E[p,q] for q in adj])/np.sqrt(m[p])
        J=complement(V)
        Y[p]=np.zeros((len(J),len(J)),complex)
        U=np.zeros_like(X[p])
        off=np.zeros((len(V),len(J)),complex)
        ix=0
        for q in adj:
            ss=slice(ix,ix+len(X[q]))
            A,B=V[:,ss],J[:,ss]
            Y[p]+=B@X[q]@B.T
            U+=A@X[q]@A.T
            off+=A@X[q]@B.T
            F[q,p]=np.sqrt(m[p])*B.T
            incident+=m[p]*norm(A@X[q])**2
            ix=ss.stop
        check(norm(U)**2+norm(Y[p])**2+2*norm(off)**2,
              sum(norm(X[q])**2 for q in adj))
        b+=m[p]*norm(X[p]-U)**2
    for q in set(q for p,q in E):
        incident2+=m[q]*norm(X[q])**2
    check(incident,incident2)
    check(energy(F,Y)+b,before)
    check_marks(F,mm)
    return F,mm,Y,b

def descent(P,n,idx):
    E,m=graph(P,n,idx)
    d={p:a.shape[0] for (p,q),a in E.items()}
    d.update({q:a.shape[1] for (p,q),a in E.items()})
    X={i:hermitian(r) for i,r in d.items()}
    initial=energy(E,X)
    bs=[]
    for h in range(2*n-1,3,-1):
        for _ in range(2):
            E,m,X,b=step(E,m,X)
            bs.append(b)
        u,v,l=params(n,h-1,idx)
        check(m,np.array([l,*(v-u),*v]))
        for i in I:
            gram=E[0,i+4].T@E[0,i+4]
            r=E[i+1,i+4].shape[0]
            vals=[u[i]]*r+[v[i]]*(len(gram)-r)
            check(eigvalsh(gram),np.array(vals))
    check(initial,sum(bs)+energy(E,X))
    return len(bs)

def projectors(P):
    return np.array([[a@a.conj().T for a in row] for row in P])

def comparison(P,R,n):
    u,v,_=parameters(n,2*n-1)
    w=np.array([np.zeros(3),u,v]).T/max(v)
    L=sum(np.kron(P[i,a],R[i,c])*abs(w[i,a]-w[i,c])
          for i in I for a in I for c in I)
    L2=np.zeros_like(L)
    for i in I:
        for a in (1,2):
            A=np.eye(P.shape[-1])-2*sum(P[i,a:])
            B=np.eye(R.shape[-1])-2*sum(R[i,a:])
            L2+=(w[i,a]-w[i,a-1])*(np.eye(len(L))-np.kron(A,B))/2
    check(L,L2)
    return L

def heat_test(P,R,n):
    spec=eigvalsh(comparison(R,R,n))
    theta,V=np.linalg.eigh(comparison(P,R,n))
    assert spec[0]>-1.e-10 and theta[0]>-1.e-10
    check(spec[0],0.)
    sz=P.shape[-1]
    m=R.shape[-1]
    for s in (1,n,n*n,10*n*n):
        full=(V*np.exp(-s*theta))@V.conj().T
        tr_aux=np.trace(full.reshape(sz,m,sz,m),axis1=1,axis2=3)
        assert eigvalsh(tr_aux)[-1]**2 <= np.exp(-s*spec).sum()+1.e-8
    return max(np.arange(1,m*m+1)/(1+n*n*spec)**2),n*n*spec[1] if m>1 else np.inf

def main(nmax):
    gaps=[];ratios=[];steps=0
    for n in range(2,nmax+1):
        trial=projectors([np.split(np.linalg.qr(random_matrix(5))[0],[1,3],axis=1)
                          for i in I])
        for idx in range(len(seeds)):
            P=solve(n,idx)
            if idx not in (4,7):
                steps+=descent(P,n,idx)
            ratio,gap=heat_test(trial,projectors(P),n)
            ratios.append(ratio)
            if idx==0:gaps.append(gap)
    print("Dimension interval 2 through",nmax)
    print("Half-steps tested",steps)
    print("Matrix and scalar equalities tested",len(errors))
    print("Largest relative residual %.3g" % max(errors))
    print("Heat inequalities tested",4*len(ratios))
    print("Maximum observed count/(1+n^2 x)^2 %.9g" % max(ratios))
    print("Minimum target n^2 times first positive eigenvalue %.9g" % min(gaps))
    assert min(gaps)>1.e-6
    print("PASS")

if __name__=="__main__":
    main(int(sys.argv[1]) if len(sys.argv)>1 else 12)
