#!/usr/bin/env python3
"""Independent exact construction of real tuples in rational metric coordinates.
Run without -O. Needs SymPy and ternary_balanced_check.py in this directory.

An optional integer argument sets the largest target rank.
The second argument, if supplied, saves the final target matrices as JSON.
To obtain ordinary real symmetric projections, conjugate each matrix P as
L P L^{-1} where L^T L equals the supplied Gram matrix G.
"""
import json
from ternary_balanced_check import seeds,adjusted,power,seed,parameters,sizes
import sys
import itertools as it
import sympy as sp

if not __debug__:
    raise RuntimeError("Enable assertions")

I=range(3)
def tuple_check(P,G,w,L):
    d=G.rows
    assert G.is_positive_definite
    eye=sp.eye(d)
    zero=sp.zeros(d)
    for i in I:
        assert sum(P[i],zero)==eye
        for a in I:
            assert G*P[i][a]==P[i][a].T*G
            for b in I:
                assert P[i][a]*P[i][b]==(P[i][a] if a==b else zero)
    assert sum((w[i][a]*P[i][a] for i,a in it.product(I,repeat=2)),zero)==L*eye
    assert sum(M.trace()**2 for row in P for M in row)==d*d+2
    for i,j in it.product(I,repeat=2):
        assert min((a*b).trace() for a,b in it.product(P[i],P[j]))>=0

def scalar(word):
    return [[sp.eye(1)*int(a==c) for a in I] for c in word]

def matrix_columns(cols,d):
    return sp.Matrix.hstack(*cols) if cols else sp.zeros(d,0)

def forward(P,G,w,L):
    """Use a nonorthonormal basis with rational Gram matrix G."""
    ll=sum(row[2] for row in w)-L
    ww=[(0,ll-v,ll-v+u) for _,u,v in w]
    assert all(0<u<v for _,u,v in ww)
    blocks=[]
    synthesis=[]
    metric=[]
    for i in I:
        for a in (0,1):
            t=w[i][2]-w[i][a]
            U=matrix_columns(P[i][a].columnspace(),G.rows)
            blocks.append((i,a+1,U.cols))
            synthesis.append(t*U)
            metric.append(t*U.T*G*U)
    V=sp.Matrix.hstack(*synthesis)
    B=sp.diag(*metric)
    assert V*B.inv()*V.T*G==ll*sp.eye(G.rows)
    K=matrix_columns(V.nullspace(),V.cols)
    assert K.cols>0 and V*K==sp.zeros(G.rows,K.cols)
    g=K.T*B*K
    C=g.inv()*K.T*B
    q=[[None]*3 for i in I]
    head=0
    for i,a,m in blocks:
        q[i][a]=sp.Rational(ll,ww[i][a])*C[:,head:head+m]*K[head:head+m,:]
        head+=m
    for row in q:
        row[0]=sp.eye(K.cols)-row[1]-row[2]
    return q,g/g[0,0],ww,ll

def construct(n,j):
    name,h0,word=seeds[j]
    k=2*n-1
    G=sp.eye(1)
    P=scalar(word)
    for h in range(h0,k+1):
        a,b,l=adjusted(n,h,j)
        w=[(0,u,v) for u,v in zip(a,b)]
        tuple_check(P,G,w,l)
        if h<k:P,G,ww,ll=forward(P,G,w,l)
    r=power(seed(word),k-h0)
    assert G.rows==sizes(n)[j]
    assert tuple(tuple(M.trace() for M in row) for row in P)==r
    return P,G

def write_target(path,n,P,G):
    entries=lambda X:[[str(q) for q in row] for row in X.tolist()]
    u,v,l=parameters(n,2*n-1)
    data={"n":n,"scale":max(2,n-1),"scaled_parameters":{"u":u,"v":v,"lambda":l},
          "Gram":entries(G),"projections":[[entries(M) for M in row] for row in P]}
    with open(path,'w') as f:json.dump(data,f,indent=2)

def run(nmax=5,path=None):
    count=0
    for n in range(2,nmax+1):
        for j,(name,h0,word) in enumerate(seeds):
            P,G=construct(n,j)
            count+=2*n-h0
            if j==0 and n==nmax and path:
                write_target(path,n,P,G)
        print("n =",n,"target and seven exact auxiliary tuples verified",flush=True)
    print("PASS. Projection tuples across recursion levels:",count)

if __name__=="__main__":
    run(int(sys.argv[1]) if len(sys.argv)>1 else 5,sys.argv[2] if len(sys.argv)>2 else None)
