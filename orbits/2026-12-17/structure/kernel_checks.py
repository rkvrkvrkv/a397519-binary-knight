#!/usr/bin/env python3
"""Finite checks for Orbit-Kernel. Standard Python 3.10+, no third-party packages."""
from collections import Counter
from itertools import product, permutations, combinations
from functools import lru_cache
from fractions import Fraction as F
from math import prod, factorial
from random import Random
import json

def sylow(q,h):
    # At level zero two singleton word orbits. Map cardinality to count.
    c=Counter({1:2})
    for j in range(h):
        r=Counter()
        for vec in product(c,repeat=q):
            r[prod(vec)]+=prod(c[v] for v in vec)
        z=Counter()
        for a,b in c.items():
            r[a**q]-=b
            z[a**q]+=b
        for a,b in r.items():
            assert b>=0 and b%q==0
            if b:z[q*a]+=b//q
        c=z
        assert sum(a*b for a,b in c.items())==2**(q**(j+1))
        if q==3:assert max(c)==3**((3**(j+1)-1)//2)
        if q==2 and j>=1:assert max(c)==2**(3*2**(j-1)-1)
    n=q**h
    def ilog(a):
        e=0
        while a>1:
            assert a%q==0
            a//=q;e+=1
        return e
    m=F(sum(a*b*ilog(a) for a,b in c.items()),n*2**n)
    # Exact upper bound log_2(3)<1.584962501 by the rational atanh series.
    def ln(z):
        u=F(z-1,z+1)
        lo=2*sum(u**i/i for i in range(1,111,2))
        return lo,lo+2*u**111/(1-u*u)
    upper=F(1) if q==2 else ln(3)[1]/ln(2)[0]
    assert upper<=F(1584962501,10**9)
    bound=(m+(F(1,n*(q-1)) if h==3 else 0))*upper
    assert bound<F(640586,10**6)
    return dict(order=q,level=h,length=n,shape_count=sum(c.values()),
                max_orbit_size=max(c),mean_logq_per_bit=str(m),
                mean_with_possible_top_bits=float(bound))
def comp(a,b):return tuple(a[i] for i in b)
def mul(g,h):return tuple(comp(a,b) for a,b in zip(g,h))
def inv(g):return tuple(tuple(a.index(i) for i in range(len(a))) for a in g)
def closure(gens):
    one=tuple(tuple(range(len(a))) for a in gens[0]);seen={one};q=[one]
    while q:
        g=q.pop()
        for h in gens:
            x=mul(g,h)
            if x not in seen:seen.add(x);q.append(x)
    return sorted(seen)
def table(G):
    lab={g:i for i,g in enumerate(G)}
    op=[[lab[mul(a,b)] for b in G] for a in G]
    n=len(G)
    assert all(op[x][0]==x and op[0][x]==x for x in range(n))
    ix=[lab[inv(a)] for a in G]
    conj=[[op[op[x][y]][ix[x]] for y in range(n)] for x in range(n)]
    return op,ix,conj
def chief(G):
    # Build chief series by minimal normal closure over the current subgroup.
    op,ix,conj=table(G);n=len(G)
    kernels=set();B={0}
    while len(B)<n:
        candidates=set()
        seen=set(B)
        for t in range(n):
            if t in seen:continue
            klass={C[t] for C in conj}
            seen.update(klass)
            A=set(B);front=list(A)
            while front:
                z=front.pop()
                for a in klass:
                    u=op[z][a]
                    if u not in A:A.add(u);front.append(u)
            candidates.add(frozenset(A))
        A=min(candidates,key=lambda x:(len(x),tuple(sorted(x))))
        kernel=frozenset(x for x in range(n) if all(op[conj[x][a]][ix[a]] in B for a in A))
        if len(kernel)<n:kernels.add(kernel)
        B=A
    return kernels,op,ix,conj
@lru_cache(None)
def loc(glist):
    return chief([(p,) for p in glist])[0]
def check(G,weights):
    n=len(G);t=len(weights)
    globalK,op,ix,conj=chief(G)
    local=[]
    for j in range(t):
        values=tuple(sorted(set(g[j] for g in G)));i={v:k for k,v in enumerate(values)}
        local.append({frozenset(k for k,g in enumerate(G) if i[g[j]] in J) for J in loc(values)})
    assert globalK==set().union(*local)
    d=min(sum(w for z,p,w in zip(G[0],g,weights) if z!=p) for g in G[1:])
    def cap(S):
        I=set(range(n))
        for J in S:I.intersection_update(J)
        return I
    for J in globalK:
        idx=[i for i in range(t) if J in local[i]]
        assert sum(weights[i] for i in idx)>=d
        assert any(all(i in idx or g[i]==G[0][i] for i in range(t)) for g in G[1:])
    N=cap(globalK)
    assert (n//len(N))**d <= prod((n//len(cap(local[i])))**weights[i] for i in range(t))
    # Independent upper central series test on N.
    Z={0}
    while Z!=N:
        Y={x for x in N if all(op[conj[x][a]][ix[a]] in Z for a in N)}
        assert len(Y)>len(Z)
        Z=Y
    return (len(G),len(N),d,len(globalK))
def families():
    # exhaustive pairs of generators inside S3 x S3 and selected S4 examples
    s3=list(permutations(range(3)));s4=list(permutations(range(4)))
    hist=Counter()
    for a,b in combinations(list(product(s3,repeat=2)),2):
        G=closure([a,b])
        hist[check(G,[3,3])]+=1
    rnd=Random(17017)
    for it in range(90):
        if it%3==0:
            gens=[(a,a,b) for a,b in [(rnd.choice(s4),rnd.choice(s3)) for _ in range(2)]]
            w=[4,4,3]
        else:
            gens=[tuple(rnd.choice(s3) for _ in range(3)) for _ in range(2)]
            w=[3,3,3]
        G=closure(gens)
        if len(G)>1:hist[check(G,w)]+=1
    return {"runs":sum(hist.values()),"kernel_profiles":len(hist),
            "nontrivial_multi_factor_cases":sum(v for k,v in hist.items() if k[3]>=2),
            "max_group_order":max(k[0] for k in hist)}
def parity_checks():
    # A nonabelian example, H=D8. H_ab generated by rotation parity and reflection.
    H=list(product(range(4),range(2)))
    def label(a):return sum(u for u,v in a)%2,sum(v for u,v in a)%2
    m=4
    valid=[a for a in product(H,repeat=m) if label(a)==(0,0)]
    top=[p for p in permutations(range(m)) if sum(p[i]>p[j] for i in range(m) for j in range(i+1,m))%2==0]
    assert len(top)*len(valid)*8==factorial(m)*len(H)**m
    for pair in combinations(range(m),2):
        assert len({tuple(a[i] for i in pair) for a in valid})==len(H)**2
        assert {tuple(p[i] for i in pair) for p in top if set(p[i] for i in pair)==set(pair)}=={pair,pair[::-1]}
    for c in (0,1):
        for d in (0,1):
            for a in product([i for i in H if i[1]==c or i[0]%2==d],repeat=2):
                assert a in {t[:2] for t in valid}
    return dict(top=len(top),base=len(valid),constraint_index=8,projections=6)
if __name__=="__main__":
    if not __debug__:raise SystemExit("Never use -O")
    print(json.dumps(dict(sylow=[sylow(q,h) for q in (2,3) for h in range(1,4)],
                          groups=families(),parity=parity_checks()),indent=2))
