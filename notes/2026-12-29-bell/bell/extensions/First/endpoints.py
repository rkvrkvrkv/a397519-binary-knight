"""Audit rank-(n-1) strategies in Bell-First. Requires Python >=3.10.
Run python3 -B endpoints.py 128 and compare endpoints.log.
All computations in this script use integer or rational arithmetic.
"""
from fractions import Fraction as Q
import sys
import itertools as it
from ternary import seed,params,step
if not __debug__:raise SystemExit("Assertions required")
def binary(n,t):
    d=n-1
    h=t/4
    L=1+h/n
    a=Q(n)
    b=a+L-t
    s=a/d-L
    diag=[]
    pairs=[]
    coeff=[]
    W=[]
    for group,(A,H,off) in enumerate(((a,h if n%2==0 else 0,0),(b,h if n%2 else 0,s+t))):
        x=[2*j*a/d-off for j in range(1,d+1)]
        assert all(0<=v<=A-H or A+H<=v<=2*A for v in x)
        p,q=A+H,A-H
        W.extend([(-1)**group*r for r in (p,q)])
        E={};m=[[],[]]
        for j,v in enumerate(x):
            if v==A:
                assert not H
                f=0;z=A
            else:
                z=H*v/(v-A)
                f=v*(2*A-v)*(1-H*H/(v-A)**2)
            if f:
                k=d-2+group-j
                assert k!=j and 0<=k<d and x[k]==2*A-v and f>0
                assert E.setdefault(tuple(sorted([j,k])),f)==f
            m[0].append((v+z)/(2*p))
            m[1].append((v-z)/(2*q))
        for row,c in zip(m,[1/(2*p),-1/(2*q)]):
            assert sum(row).denominator==1
            r=[v*v for v in row]
            for (j,k),f in E.items():
                assert row[j]+row[k]==1
                r[j]+=c*c*f;r[k]+=c*c*f
            assert row==r
            diag.append(row);pairs.append(E);coeff.append(c)
        assert coeff[-2]*p+coeff[-1]*q==0
    assert len(set(pairs[0]).union(pairs[2]))==d-1
    assert all(sum(w*r[l] for w,r in zip(W,diag))==t+s for l in range(d))
    gr=lambda i,j:sum(x*y for x,y in zip(diag[i],diag[j]))+2*coeff[i]*coeff[j]*sum(pairs[i][g] for g in pairs[i].keys() & pairs[j].keys())
    assert all(gr(i,i)==sum(diag[i]) for i in range(4))
    F=t*t-2*t*sum(w*sum(r) for w,r in zip(W,diag))/d
    F+=sum(W[i]*W[j]*gr(i,j) for i,j in it.product(range(4),repeat=2))/d
    assert F==s*s
    return F

def ternary(n,t):
    d=n-1
    s=Q(-1,d)
    j=2*d-1
    w,L=((0,6-t,8),(0,2+t,4),(0,1,2)),4
    for _ in range(2): w,L=params(w,L)
    w2=tuple((0,u+(j//2)*s,v+j*s) for z,u,v in w)
    L2=L+(1+j+j//2)*s
    assert L2==w2[-1][-1]==12-s and min(u>0 and v>u for _,u,v in w2)
    S=seed((w2,L2,(0,0,2)))
    for _ in range(j):
        S=step(S);w,L=params(w,L)
    v,l,r,m,G=S
    assert v==w and l==L+s and d==r and min(G.values())>=0
    assert all(G[i,a,i,c]==(m[i][a] if a==c else 0) for i,a,c in it.product(range(3),repeat=3))
    assert all(sum(G[i,a,k,c] for c in range(3))==m[i][a] for i,a,k in it.product(range(3),repeat=3))
    F=L*L-2*L*sum(w[i][a]*m[i][a] for i,a in it.product(range(3),repeat=2))/d
    F+=sum(w[i][a]*w[k][c]*g for (i,a,k,c),g in G.items())/d
    assert F==s*s
    return F
def run(nmax):
    total=0
    for n in range(3,nmax+1):
        for f,cap in ((binary,Q(4*n,(4*n+1)*(n-1))),(ternary,Q(1,n-1))):
            for t in sorted(set([cap/2,cap,(cap+Q(1,2))/2])):
                v=f(n,t)
                assert (v<t*t)==(cap<t) and (v==t*t)==(cap==t)
                total+=1
                if n<=4:print(f.__name__,n,'t',t,'local',t*t,'rank',n-1,'loss',v)
    print(total,'lower rank strategies for n=3 through',nmax,'passed.')
if __name__=='__main__':run(int(sys.argv[1]) if len(sys.argv)>1 else 128)

