#!/usr/bin/env python3
"""Check both constructions in Bell-First. Python >=3.10, no third-party packages.
--through N for binary targets. --ternary M for ternary targets.
--example N --out file.json for both exact tables.
The uniform noise calculation uses equiprobable output pairs.
"""
from fractions import Fraction as Q
import argparse, itertools, json
from ternary import seed,step,I
if not __debug__:
    raise RuntimeError('Assertions must be enabled')
def c(n):
    return Q(1,max(2,n-1))
def binary_cap(n):
    return min(Q(1,2),Q(4*n,(n-1)*(4*n+1)))
def binary(n):
    t=binary_cap(n); h=t/4
    a=Q(n)
    e,f=(h,0) if n%2==0 else (0,h)
    L=1+h/n
    b=a+L-t
    weights=[(0,a+e),(0,a-e),(0,-b-f),(0,-b+f)]
    x=[2*a-j*L if j%2==0 else (j+1)*L for j in range(n)]
    assert len(set(x))==n and min(v-u for u,v in itertools.pairwise(sorted(x)))>=1
    # A P is diagonal plus disjoint symmetric swaps.
    D=[]; keys=[]; off=[]
    for group,A,H,offset in [(0,a,e,0),(1,b,f,t)]:
        p,q=A+H,A-H
        r=[v-offset for v in x]
        idx={z:i for i,z in enumerate(r)}
        dg=[[],[]]; E={}
        for i,z in enumerate(r):
            assert 0<=z<=q or p<=z<=2*A
            d=H*z/(z-A) if H else Q(0)
            s=z*(2*A-z)*(1-(H/(z-A))**2 if H else 1)
            assert s>=0
            dg[0].append((z+d)/(2*p))
            dg[1].append((z-d)/(2*q))
            if s:
                j=idx[2*A-z]
                assert abs(i-j)==1 and min(i,j)%2==1-group
                key=tuple(sorted((i,j)))
                assert E.setdefault(key,s)==s
        for row,v in zip(dg,(1/(2*p),-1/(2*q))):
            assert sum(row).denominator==1
            diag=[z*z for z in row]
            for (i,j),s in E.items():
                assert row[i]+row[j]==1
                diag[i]+=s*v*v;diag[j]+=s*v*v
            assert diag==row
            D.append(row); keys.append(E); off.append(v)
        assert p*off[-2]+q*off[-1]==0
    assert set(keys[0]).isdisjoint(keys[2])
    assert len(keys[0])+len(keys[2])==n-1
    assert all(sum(w[1]*D[i][l] for i,w in enumerate(weights))==t for l in range(n))
    m=[[n-sum(u),sum(u)] for u in D]
    G={}
    for i,j in itertools.product(range(4),repeat=2):
        v=sum(z*y for z,y in zip(D[i],D[j]))
        if i//2==j//2: v+=2*off[i]*off[j]*sum(keys[i].values())
        G[i,1,j,1]=v; G[i,1,j,0]=m[i][1]-v
        G[i,0,j,1]=m[j][1]-v; G[i,0,j,0]=n-m[i][1]-m[j][1]+v
    return weights,t,n+2,m,G,(0,)*4
def ternary(n):
    t=c(n)
    S=seed((((0,6-t,8),(0,2+t,4),(0,1,2)),4,(0,2,0)))
    for k in range(2*n-1):
        S=step(S)
    w,L,d,m,G=S
    assert d==n
    return w,L,max(r[2] for r in w),m,G,tuple((a+2*n-1)%3 for a in I)
def check(n,S):
    w,L,b,m,G,s=S
    d=len(w); k=len(w[0])
    t=binary_cap(n) if d==4 else c(n); X=range(d); A=range(k)
    cells=list(itertools.product(X,A,X,A))
    assert len(G)==(d*k)**2 and min(G.values())>=0
    for i,a,j,u in cells:
        assert G[i,a,j,u]==G[j,u,i,a]
        if i==j:assert G[i,a,j,u]==(m[i][a] if a==u else 0)
    for i,a in itertools.product(X,A):
        assert sum(m[i])==n and w[i][0]==0
        assert max(w[i])-min(w[i])<=b
        for j in X:assert sum(G[i,a,j,u] for u in A)==m[i][a]
        assert sum(w[j][u]*G[i,a,j,u] for j in X for u in A)==L*m[i][a]
    F=L*L-2*L*sum(w[i][a]*m[i][a] for i in X for a in A)/Q(n)
    F+=sum(w[i][a]*w[j][u]*G[i,a,j,u] for i,a,j,u in cells)/Q(n)
    assert F==0
    words=list(itertools.product(A,repeat=d))
    C={x:sum(w[i][x[i]] for i in X)-L for x in words}
    best=[]
    for x,y in itertools.product(words,repeat=2):
        score=C[x]*C[y]+10*b*b*sum(r!=u for r,u in zip(x,y))
        assert score>=t*t
        if score==t*t: best.append((x,y))
    assert best==[(s,s)]
    fullnoise=(sum(sum(row) for row in w)/Q(k)-L)**2+10*b*b*d*(1-Q(1,k))
    return dict(weights=w,scalar=L,b=b,word=s,local_minimum=t*t,quantum_minimum=0,
        uniform_behavior_noise_boundary=t*t/fullnoise,marginal_counts=m,
        joint=[[[[G[i,a,j,u]/Q(n) for u in A] for a in A] for j in X] for i in X])
def main():
    arg=argparse.ArgumentParser(description=__doc__)
    arg.add_argument('--through',type=int,default=128)
    arg.add_argument('--ternary',type=int,default=64)
    arg.add_argument('--example',type=int)
    arg.add_argument('--out',default='first.json')
    a=arg.parse_args()
    if a.example:
        n=a.example
        assert n>=2
        data=dict(n=n,indexing='joint[inputA][inputB][outA][outB] indexed from 0',
                  binary=check(n,binary(n)),ternary=check(n,ternary(n)))
        with open(a.out,'w') as f:json.dump(data,f,default=str,indent=2)
        return
    assert a.through>=2 and a.ternary>=2
    for func,m,r in [(binary,a.through,256),(ternary,a.ternary,729)]:
        for n in range(2,m+1):
            out=check(n,func(n))
            if n<=5 or n in (10,20,50,100,m):
                print(func.__name__,n,'local minimum',out['local_minimum'],
                      'uniform behavior noise must be below',float(out['uniform_behavior_noise_boundary']),flush=True)
        print('PASS',func.__name__,m-1,'exact targets,',r*(m-1),'local pairs')
if __name__=='__main__':main()

