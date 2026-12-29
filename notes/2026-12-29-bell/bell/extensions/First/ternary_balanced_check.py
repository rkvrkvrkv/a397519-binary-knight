#!/usr/bin/env python3
"""Integer audit for the ternary score with t=1/(max(2,n-1)).

Only the Python standard library is needed. The default tests n=2,...,1024.
The identities for general n are proved in the manuscript.
"""
from itertools import product
from sys import argv

if not __debug__:
    raise RuntimeError("Enable assertions")

I=range(3)
words=tuple(product(I,repeat=3))
seeds=(
    ("Q",0,(0,2,0)),
    ("A",1,(1,1,0)),
    ("B",0,(0,1,0)),
    ("C",0,(0,1,1)),
    ("D",0,(0,2,1)),
    ("E",0,(1,0,0)),
    ("F",1,(2,0,0)),
    ("S",0,(0,1,2)),
)
def seed(word):
    return tuple(tuple(int(a==c) for c in I) for a in word)

def dim(p):
    d=sum(p[0])
    assert sum(p[1])==sum(p[2])==d
    return d

def push(p):
    h=dim(p)-sum(z for x,y,z in p)
    return tuple((h+z,x,y) for x,y,z in p)

def power(p,k):
    for _ in range(k):
        p=push(p)
    return p

def chi(p,r):
    return dim(p)*dim(r)-sum((y+z)*u+z*v for (x,y,z),(u,v,w) in zip(p,r))

def forward(params):
    u,v,l=params
    L=sum(v)-l
    return tuple(L-z for z in v), tuple(L-z+y for y,z in zip(u,v)), L

def plus(X,Y):
    u,v,l=X
    a,b,c=Y
    return tuple(x+y for x,y in zip(u,a)),tuple(x+y for x,y in zip(v,b)),l+c

def scale(m,params):
    u,v,l=params
    return tuple(m*x for x in u),tuple(m*x for x in v),m*l

def uniform(A,B,C):
    return (A,)*3,(B,)*3,C

bases=[((6,2,1),(8,4,2),4)]
drifts=[((-1,1,0),(0,0,0),0)]
for j in range(6):
    bases.append(forward(bases[-1]))
    drifts.append(forward(drifts[-1]))
assert bases[6]==plus(bases[0],uniform(11,22,33))
assert drifts[3:6]==drifts[:3]

def parameters(n,h):
    """Shifted weights at level h, scaled by max(2,n−1)."""
    unit=max(2,n-1)
    raw=plus(bases[h%6],scale(h//6,uniform(11,22,33)))
    return plus(scale(unit,raw),drifts[h%3])

def sizes(n):
    return n,n,2*n,n+1,1,2*n,n,1

def numerators(n):
    """Values m*delta scaled by max(2,n−1), in table order."""
    T=max(2,n-1)
    return 0,-2*T,-2*T+1,-T+1,T,2*T-1,-2*T-1,1

def adjusted(n,h,j):
    k=2*n-1
    a=k-h
    return plus(scale(sizes(n)[j],parameters(n,h)),
                scale(numerators(n)[j],uniform(a//2,a,1+a+a//2)))

def validate_tuple(n,j,p):
    k=2*n-1
    name,h0,word=seeds[j]
    m=sizes(n)[j]
    gap=numerators(n)[j]
    assert dim(p)==m and min(min(r) for r in p)>=0
    u,v,l=parameters(n,k)
    assert sum(u[i]*p[i][1]+v[i]*p[i][2] for i in I)==l*m+gap
    u,v,l=adjusted(n,h0,j)
    assert sum((0,u[i],v[i])[a] for i,a in enumerate(word))==l
    assert min(v)>0
    for i,a in enumerate(word):
        h=v[i]-(0,u[i],v[i])[a]
        assert h>=0 and ((h==0)==(a==2))
    # Gaps from level 2 on are affine separately in each residue
    # class modulo 6. Check both endpoints of every progression.
    levels=set(range(h0,min(8,k+1)))|set(range(max(h0,k-5),k+1))
    for h in levels:
        u,v,l=adjusted(n,h,j)
        if h>h0 or j not in (1,6):
            assert all(0<a<b for a,b in zip(u,v))
        if h<k:
            nxt=adjusted(n,h+1,j)
            assert nxt==forward((u,v,l)) and max(v)<nxt[2]

def reference_forms(p):
    d=dim(p)
    x,y,z=zip(*p)
    a,b,c=[s+t for s,t in zip(y,z)]
    return (d-a-b,d-a-z[1]-c,d-a-z[1]-z[2],
            -d+z[1]+c,a,-z[0],-d+b+z[2])

def coeffs(n,plus_sign):
    if plus_sign:
        return n,0,n+1,1,2*n+2,n,1
    return n,n-1,n+1,0,2*n+1,n,1

def validate_euler(n,p0,p,rr):
    q=rr[0]
    forms=tuple(chi(p,r) if v<0 else chi(r,p)
                for r,v in zip(rr[1:],numerators(n)[1:]))
    assert forms==reference_forms(p0)
    for sign in (True,False):
        h=chi(p,q) if sign else chi(q,p)
        assert dim(p)-n*h==sum(a*b for a,b in zip(coeffs(n,sign),forms))

def deterministic(n):
    u,v,l=parameters(n,2*n-1)
    b=max(v)
    errors=[sum((0,u[i],v[i])[a] for i,a in enumerate(w))-l for w in words]
    sat=[]
    for i,x in enumerate(words):
        for j,y in enumerate(words):
            loss=errors[i]*errors[j]+10*b*b*((x[0]!=y[0])+(x[1]!=y[1])+(x[2]!=y[2]))
            assert loss>=1
            if loss==1:sat.append((x,y))
    S=tuple((2*n-1+i)%3 for i in I)
    assert sat==[(S,S)]

def main(nmax=1024):
    p0s=tuple(map(seed,words))
    for p,r in product(p0s,repeat=2):
        assert chi(p,r)==chi(push(p),push(r))
    ps=tuple(push(p) for p in p0s)
    rr=tuple(power(seed(w),1-h) for name,h,w in seeds)
    for n in range(2,nmax+1):
        ps=tuple(power(p,2) for p in ps)
        rr=tuple(power(p,2) for p in rr)
        for j,p in enumerate(rr):
            validate_tuple(n,j,p)
        q=rr[0]
        assert q[1][2*n%3]==(n+1)//3 and rr[-1][1][2*n%3]==1
        assert chi(q,q)==1
        assert all(chi(q,r)==0 if t<0 else chi(r,q)==0
                   for r,t in zip(rr[1:],numerators(n)[1:]))
        for p0,p in zip(p0s,ps):
            validate_euler(n,p0,p,rr)
        deterministic(n)
    print("Dimension interval 2 through",nmax)
    print("Target and auxiliary tuples checked:",8*(nmax-1))
    print("Bilinear invariance:",len(p0s)**2,"pairs")
    print("Euler identities including every scalar generator:",2*27*(nmax-1))
    print("Local word pairs:",729*(nmax-1))
    print("PASS")

if __name__=="__main__":
    main(int(argv[1]) if len(argv)>1 else 1024)

