#!/usr/bin/env python3
"""Verify the upward graph covariance argument on small instances.

Requires ternary_heat_check.py, ternary_balanced_check.py and NumPy.
The dense checks grow quickly. The default tests n=3,...,6.
Run with BLAS threads limited to one on small systems.
These are finite diagnostics independent of the proof.
"""
import sys
import numpy as np
from numpy.linalg import norm,eigvalsh
from ternary_heat_check import graph, step, solve, seeds, check, errors

if not __debug__:
    raise RuntimeError("Enable assertions for the test")

def row_op(A,B):
    """Row-major linear operator on matrices, X -> A X B*."""
    return np.kron(A,B.conj())

class Graph:
    def __init__(self,E,m):
        self.E=E
        self.m=m
        self.r={p:B.shape[0] for (p,q),B in E.items()}
        self.r.update({q:B.shape[1] for (p,q),B in E.items()})
        self.vertices=sorted(self.r)
        self.active=sorted(set(p for p,q in E))
        self.opp=sorted(set(q for p,q in E))
        self.adj={p:[q for i,q in E if i==p] for p in self.active}
        self.col={}
        self.v=0
        for p in self.vertices:
            self.col[p]=slice(self.v,self.v+self.r[p]**2)
            self.v+=self.r[p]**2
        self.e=sum(A.size for A in E.values())
        assert self.v-self.e==1
        self.K=self.incidence(E)
        K2=self.incidence({(q,p):B.T for (p,q),B in E.items()})
        check(self.K.T@self.K,K2.T@K2)
    def incidence(self,E):
        K=np.zeros((self.e,self.v))
        a=0
        for (p,q),B in E.items():
            b=a+B.size
            K[a:b,self.col[p]]=row_op(np.eye(self.r[p]),B.T)
            K[a:b,self.col[q]]=-row_op(B,np.eye(self.r[q]))
            a=b
        return K
    def vertex_norms(self):
        return {p:np.trace(self.cov[col,col]) for p,col in self.col.items()}
    def upward(self,old):
        """Construct T_j T_j* directly by matrix multiplication."""
        L=np.zeros((self.v,old.v))
        fresh=np.zeros((self.v,self.v))
        for q in self.opp:
            L[self.col[q],old.col[q]]=np.eye(self.r[q]**2)
        for p in self.active:
            fresh[self.col[p],self.col[p]]=np.eye(self.r[p]**2)/self.m[p]
            for q in self.adj[p]:
                A=self.E[p,q]
                L[self.col[p],old.col[q]]=row_op(A,A)/self.m[p]
        self.cov=L@old.cov@L.T+fresh
        self.base_edges=old.base_edges
        W=np.eye(self.e)-self.K@self.cov@self.K.T
        ev=eigvalsh(W)
        assert ev[0]>-1.e-7 and ev[-1]<1+1.e-7
        assert np.count_nonzero(ev>1.e-7)<=self.base_edges
        self.check_identities(old)
        return self.v
    def check_identities(self,old):
        oldd=old.vertex_norms()
        newd=self.vertex_norms()
        lhs=sum(self.m[p]*newd[p] for p in self.active)
        lhs-=sum(self.m[q]*oldd[q] for q in self.opp)
        rhs=0
        for p in self.active:
            r,s=self.r[p],old.r[p]
            U=np.zeros((r*s,old.v))
            V=np.zeros((s*s,old.v))
            for q in self.adj[p]:
                A=self.E[p,q]
                B=old.E[q,p].T
                U[:,old.col[q]]=row_op(A,B)/self.m[p]
                V[:,old.col[q]]=row_op(B,B)/self.m[p]
            D=-V
            D[:,old.col[p]]=np.eye(s*s)
            off=U@old.cov@U.T
            diag=D@old.cov@D.T
            mix=D@old.cov@V.T
            assert np.linalg.matrix_rank(mix,tol=1.e-7)<=2*self.base_edges+1
            tr_off=np.trace(off)
            tr_diag=np.trace(diag)
            tr_mix=np.trace(mix)
            assert -1.e-7 < r*s-self.m[p]*tr_off < self.base_edges+1.e-7
            assert -1.e-7 < s*s-self.m[p]*tr_diag < self.base_edges+1.e-7
            diff=newd[p]+oldd[p]-sum(oldd[q] for q in self.adj[p])
            check(diff,r*r/self.m[p]+tr_diag+2*tr_mix-2*tr_off)
            rhs+=r*r-self.m[p]*tr_off
        check(lhs,rhs)

def run(n,idx):
    E,m=graph(solve(n,idx),n,idx)
    levels=[Graph(E,m)]
    X={p:np.zeros((d,d),complex) for p,d in levels[-1].r.items()}
    for j in range(4*n-2,6,-1):
        E,m,X,_=step(E,m,X)
        levels.append(Graph(E,m))
    levels.reverse()
    levels[0].cov=np.zeros((levels[0].v,levels[0].v))
    levels[0].base_edges=levels[0].e
    ratios=[]
    for j,(old,current) in enumerate(zip(levels,levels[1:]),7):
        current.upward(old)
        ratios.append(np.trace(current.cov)/(j*(1+np.log(j))**2))
    return max(ratios),len(ratios),levels[-1].v

def main(nmax):
    ratios=[];steps=0;dims=[]
    for n in range(3,nmax+1):
        for idx in (0,1,2,3,5,6):
            ratio,num,dim=run(n,idx)
            ratios.append(ratio);steps+=num;dims.append(dim)
    print("Dimension interval 3 through",nmax)
    print("Towers",len(ratios))
    print("Upward steps",steps)
    print("Largest matrix-space dimension",max(dims))
    print("Matrix and scalar equalities",len(errors))
    print("Largest relative residual %.4g" % max(errors))
    print("Largest observed trace/(j (1+log j)^2) %.8g" % max(ratios))
    print("PASS")

if __name__=="__main__":
    main(int(sys.argv[1]) if len(sys.argv)>1 else 6)
