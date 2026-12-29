#!/usr/bin/env python3
"""Construct and verify a rational two-qubit violation for a binary facet.

Input format: matrix C of integer loss coefficients with deterministic
loss (1,s)^T C (1,t). Supports any local bound. Python >= 3.10.
"""
from itertools import product,combinations
from fractions import Fraction as Q
import math,sys,json
from pathlib import Path
if not __debug__:raise SystemExit("Run without -O")

def reduce_int(v):
    g=math.gcd(*v)
    return [x//g for x in v] if g>1 else v

def rank(rows):
    basis={}
    for v in rows:
        for i in range(len(v)):
            x=v[i]
            if not x:continue
            if i not in basis:
                basis[i]=v
                break
            w=basis[i]
            v=reduce_int([w[i]*t-x*y for t,y in zip(v,w)])
    return len(basis)

def analyze(C):
    n,m=len(C)-1,len(C[0])-1
    assert 1<=min(n,m)<=5 and all(len(row)==m+1 and all(type(x) is int for x in row) for row in C)
    h=None;T=[]
    for s in product((0,1),repeat=n):
        for t in product((0,1),repeat=m):
            loss=sum(C[i][j]*x*y for i,x in enumerate((1,)+s) for j,y in enumerate((1,)+t))
            if h is None or loss<h:h=loss;T=[]
            if loss==h:T.append((s,t))
    r=rank([[x*y for x in (1,)+s for y in (1,)+t] for s,t in T])
    if r!=(n+1)*(m+1)-1:raise ValueError(f'Tight rank {r}, expected {(n+1)*(m+1)-1} for a facet.')
    for i,j in product(range(n),range(m)):
        if len({(s[i],t[j]) for s,t in T})!=4:raise ValueError("Event positivity excluded.")
    return h,T,r

def positive(H):
    """Return integral x with x^T H x > 0, or None for negative semidefinite."""
    n=len(H)
    if n==0:return None
    for i in range(n):
        if H[i][i]>0:return [int(i==j) for j in range(n)]
        if H[i][i]==0:
            for j in range(n):
                if H[i][j]:
                    v=[0]*n
                    v[i]=1-H[j][j] if H[j][j]<=0 else 1
                    v[j]=1 if H[i][j]>0 else -1
                    return v
    pivot=next((i for i in range(n) if H[i][i]!=0),None)
    if pivot is None:return None
    if pivot:
        # The omitted prefix is a zero block.
        v=positive([row[pivot:] for row in H[pivot:]])
        return None if v is None else [0]*pivot+v
    a=-H[0][0]
    h=H[0][1:]
    S=[[a*t+h[i]*h[j] for j,t in enumerate(row[1:])] for i,row in enumerate(H[1:])]
    g=math.gcd(*(x for row in S for x in row))
    v=positive([[x//(g or 1) for x in row] for row in S])
    return None if v is None else reduce_int([sum(x*y for x,y in zip(h,v))]+[a*x for x in v])

def direction(C,U,V):
    n,m=len(C)-1,len(C[0])-1
    H=[[0]*(n+m) for _ in range(n+m)]
    weights=[]
    for i,j in product(range(n),range(m)):
        w=C[1+i][1+j]*(U[0][i]-V[0][i])*(U[1][j]-V[1][j])
        if w:
            weights.append((i,n+j,w))
            H[i][i]+=w;H[n+j][n+j]+=w
            H[i][n+j]=H[n+j][i]=-w
    v=positive(H)
    if v is None:return
    q=reduce_int([2*x-min(v)-max(v) for x in v])
    M=max(map(abs,q))
    edges=[(q[i]**2,q[j]**2,w*(q[i]-q[j])**2) for i,j,w in weights]
    delta=sum(e for a,b,e in edges)
    assert delta>0 and M>0
    def score(l):
        z=l*l
        return sum(Q(e*z,2*(z+a)*(z+b)) for a,b,e in edges if e)
    l=M
    while score(l)<=0:l*=2
    return min((-score(k),[Q(x,k) for x in q]) for k in sorted({max(1,l//2),l,2*l,4*l}))

def operators(U,V,q):
    # For each setting record the projector for answer 1 as (00,01,11).
    out=[]
    for a,b,x in zip(U[0]+U[1],V[0]+V[1],q,strict=True):
        t=1/(1+x*x)
        out.append([b+(a-b)*t,(a-b)*x*t,a+(b-a)*t])
    return out

def evaluate(C,M):
    n,m=len(C)-1,len(C[0])-1
    assert len(M)==n+m
    for a,b,c in M:
        assert a*a+b*b==a and c*c+b*b==c and b*(a+c)==b
    A=[[1,0,1]]+M[:n]
    B=[[1,0,1]]+M[n:]
    return sum(Q(C[i][j],2)*(a*d+2*b*e+c*f) for i,(a,b,c) in enumerate(A)
               for j,(d,e,f) in enumerate(B))

def generate(C,cap=100):
    h,T,r=analyze(C)
    candidates=[]
    for U,V in combinations(T,2):
        hit=direction(C,U,V)
        if hit:
            candidates.append((*hit,U,V))
            if len(candidates)>=cap:break
    if not candidates:raise ArithmeticError("No direction. Check hypotheses and implementation.")
    value,q,U,V=min(candidates)
    P=operators(U,V,q)
    assert evaluate(C,P)==h+value<h
    return dict(matrix=C,local_min=h,tight_count=len(T),tight_rank=r,
                tight_pair=[U,V],slopes=q,projectors_00_01_11=P,
                quantum_loss=h+value,violation=-value)

def recheck(d):
    C=d['matrix']
    h,T,r=analyze(C)
    U,V=[tuple(map(tuple,x)) for x in d['tight_pair']]
    assert U in T and V in T and h==d['local_min'] and r==d['tight_rank'] and len(T)==d['tight_count']
    P=[[Q(x) for x in row] for row in d['projectors_00_01_11']]
    assert operators(U,V,list(map(Q,d['slopes'])))==P
    loss=evaluate(C,P)
    assert loss==Q(d['quantum_loss'])==h-Q(d['violation'])<h
    return h,loss,h-loss

def inn(n):
    C=[[0]*(n+1) for _ in range(n+1)]
    C[1][0]=1
    for j in range(1,n+1):
        C[0][j]=int(j>1)
        C[1][j]=-1
        for i in range(2,n+1):C[i][j]=int(i>j)-int(i==j)
    return C

if __name__=='__main__':
    if len(sys.argv)==3 and sys.argv[1]=='verify':
        print('Local, quantum, gap:',*[str(x) for x in recheck(json.loads(Path(sys.argv[2]).read_text()))])
    elif len(sys.argv)==3:
        what,target=sys.argv[1:]
        C=inn(int(what)) if what in ('2','3','4','5') else json.loads(Path(what).read_text())
        data=json.dumps(generate(C),default=str,indent=2)
        print('Local, quantum, gap:',*[str(x) for x in recheck(json.loads(data))])
        Path(target).write_text(data+'\n')
    else:raise SystemExit('Use witness.py [2|3|4|5|matrix.json] output.json or witness.py verify output.json')

