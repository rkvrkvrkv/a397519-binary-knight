"""Finite consistency tests using exact likelihood sums. Run python3 noise_audit.py.
Each BSC weight is multiplied by q**n when p=1/q. No random samples.
"""
from fractions import Fraction as F
from collections import Counter, defaultdict
from itertools import permutations, product, combinations, combinations_with_replacement
from functools import lru_cache
from math import log2, prod
from matching_audit import all_transitive

@lru_cache(None)
def kernel(n,q):
    return [(q-1)**(n-i.bit_count()) for i in range(1<<n)]
def success(C,n,q):
    w=kernel(n,q)
    return F(sum(max(w[x^y] for x in C) for y in range(1<<n)),len(C)*q**n)

def rotations(u,b):
    for _ in range(b):
        yield u
        u=(u>>1)|((u&1)<<(b-1))
def word(v,b):
    return sum(x<<(b*i) for i,x in enumerate(v))
def lift():
    cases=0
    for b in (1,2,3):
        for k in (2,3):
            n=b*k
            for seed in combinations_with_replacement(range(1<<b),k):
                inn=sorted(set(seed))
                if len(inn)<=1: continue
                outer={word(z,b) for z in permutations(seed)}
                rot={word(z,b) for a in zip(*(rotations(x,b) for x in seed)) for z in permutations(a)}
                assert outer<=rot and len(rot)<=b*len(outer)
                for q in (4,10):
                    W=kernel(b,q)
                    scores=Counter()
                    for y in range(1<<b):
                        x=max(inn,key=lambda u:W[u^y])
                        scores[x]+=W[x^y]
                    # Deterministic ML for the inner code, ties resolved by lowest word.
                    allright=prod(F(scores[x],q**b) for x in seed)
                    p0=success(outer,n,q)
                    p1=success(rot,n,q)
                    assert 0<allright<=p0 and p1*len(rot)>=p0*len(outer)
                    # Compare to the sphere upper bound for equiprobable messages.
                    costs=sorted(kernel(n,q),reverse=True)
                    for C,p in [(outer,p0),(rot,p1)]:
                        t,s=divmod(1<<n,len(C))
                        assert p*q**n<=sum(costs[:t])+F(s,len(C))*costs[t]
                    cases+=1
    print('Block decoder, synchronized cyclic enlargement and sphere bound:',cases,'exact BSC tests.')

def entropy(p):
    return -sum(float(t)*log2(float(t)) for t in (p,1-p) if t)
def nested():
    cnt=active=constant=0
    for n in range(2,6):
        X=list(product([0,1],repeat=n))
        for G in all_transitive(n):
            seen=set()
            for u in X:
                if u in seen:continue
                C={tuple(u[i] for i in g) for g in G}
                seen.update(C)
                if len(C)==1:continue
                for a in range(2,n+1):
                    for A in combinations(range(n),a):
                        K=[g for g in G if all(i in A or g[i]==i for i in range(n))]
                        if len({g[A[0]] for g in K})!=a:continue
                        images={tuple(sorted(g[i] for i in A)) for g in G}
                        good=[S for S in images if len({u[i] for i in S})>1]
                        t=F(len(good),len(images))
                        if t==0:
                            constant+=1
                            assert len(C)**a<=2**n
                        assert log2(len(C))*a/n<=entropy(t)+(1-t)+float(t)*log2(2**a-2)+1e-10
                        used=set()
                        m=0
                        for S in good:
                            if used.isdisjoint(S):used.update(S);m+=1
                        assert m>=t*n/a**2
                        if log2(len(C))*a/n>2:active+=1
                        for q in (4,10):
                            P=success({word(x,1) for x in C},n,q)
                            assert P<=(1-F(2,q)**a/2)**m
                        cnt+=1
    print('Local symmetry, entropy, packing and success:',cnt,'orbit-window cases at two noise levels;',active,'above simple entropy threshold,',constant,'constant-window cases.')

def types():
    # Graph by joint types. Test the mean, expurgation and reciprocal-list bound exactly.
    cnt=0
    for b in range(2,6):
        words=list(product([0,1],repeat=b))
        def tp(x,y):return tuple(Counter(zip(x,y))[k] for k in product([0,1],repeat=2))
        for w in range(1,b):
            X=[x for x in words if sum(x)==w]
            N=len(X)
            for Q in {tp(X[0],y) for y in words}:
                adj={x:{y for y in words if tp(x,y)==Q} for x in X}
                outputs=set.union(*adj.values())
                d=len(adj[X[0]])
                e=N*d//len(outputs)
                assert {len(t) for t in adj.values()}=={d}
                assert {sum(y in t for t in adj.values()) for y in outputs}=={e}
                for M in range(1,N//2+1):
                    avg=1+F((2*M-1)*(e-1),N-1)
                    assert avg<=1+F(2*M*d,len(outputs))
                    total=0
                    num=0
                    for sample in combinations(X,2*M):
                        c=Counter(y for x in sample for y in adj[x])
                        load={x:F(sum(c[y] for y in adj[x]),d) for x in sample}
                        mu=sum(load.values())/(2*M)
                        total+=mu
                        num+=1
                        if mu<=avg:
                            keep=[x for x in sample if load[x]<=2*avg][:M]
                            assert len(keep)==M
                            c=Counter(y for x in keep for y in adj[x])
                            assert all(sum(F(1,c[y]) for y in adj[x])>=d/(2*avg) for x in keep)
                    assert total/num==avg
                    cnt+=num
    print('All binary type-shell samples through b=5:',cnt,'exact load checks.')
if __name__=='__main__':
    assert __debug__
    lift()
    nested()
    types()
