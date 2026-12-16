"""Finite tests for the private note. Python 3.10+ standard library only.
Integer likelihoods and exact tie splitting. Entropies use floating point.
All groups are labelled. Column permutations of a channel are not quotiented.
"""
from collections import Counter, defaultdict
from functools import lru_cache
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement, permutations, product
from math import fsum, lcm, log2, prod

TOL = 3e-10
def act(x, g):
    return tuple(x[i] for i in g)

def generated(n, gens):
    one = tuple(range(n))
    got, stack = {one}, [one]
    while stack:
        g = stack.pop()
        for h in gens:
            v = act(g, h)
            if v not in got:
                stack.append(v)
                got.add(v)
    return frozenset(got)

@lru_cache(None)
def transitive(n):
    # Generate every subgroup by adding a generator, starting at the identity.
    perms = list(permutations(range(n)))
    initial = frozenset([perms[0]])
    seen, todo, out = {initial}, [(initial, ())], []
    while todo:
        G, gens = todo.pop()
        if len({g[0] for g in G}) == n:
            out.append(G)
        for h in perms:
            if h in G:
                continue
            H = generated(n, gens+(h,))
            if H not in seen:
                seen.add(H)
                todo.append((H, gens+(h,)))
    assert len(out) == [0,1,1,2,9,20][n]
    return tuple(out)

@lru_cache(None)
def words(q, n):
    return tuple(product(range(q), repeat=n))

def orbits(q, n, G):
    seen = set()
    for x in words(q, n):
        if x not in seen:
            C = tuple(sorted({act(x,g) for g in G}))
            seen.update(C)
            yield C

def windows(n,G):
    for a in range(2,n+1):
        for A in combinations(range(n),a):
            # Restrict the full pointwise stabilizer of the outside to A.
            outside = set(range(n)).difference(A)
            H = frozenset(tuple(A.index(g[i]) for i in A)
                          for g in G if all(g[i]==i for i in outside))
            if len({g[0] for g in H}) == a:
                for K in transitive(a):
                    if K <= H:
                        yield A,K,K == H

def entropy(c):
    m = sum(c.values())
    return fsum((v/m)*log2(m/v) for v in c.values() if v)

def denom(W):
    d = sum(W[0])
    assert d > 0 and all(sum(row)==d and min(row)>=0 and
                         len(row)==len(W[0]) for row in W)
    return d

def lik(W, x, y):
    return prod(W[u][v] for u,v in zip(x,y))

def overlap(W):
    b = min(sum(map(min,zip(r,s))) for r,s in combinations(W,2))
    return F(sum(map(min,zip(*W))),denom(W)), F(b,denom(W))

@lru_cache(None)
def local(W, K):
    a = len(next(iter(K)))
    d = denom(W)**a
    labels, mass, score, ties, size = {}, {}, {}, {}, {}
    _,delta = overlap(W)
    for j,C in enumerate(orbits(len(W),a,K)):
        for u in C:
            labels[u] = j
        size[j] = len(C)
        for z in words(len(W[0]),a):
            m = max(lik(W,x,z) for x in C)
            score[j,z] = m
            ties[j,z] = tuple(x for x in C if lik(W,x,z)==m)
        mass[j] = F(sum(score[j,z] for z in words(len(W[0]),a)),d*len(C))
        separated = all(any(all(r*s==0 for r,s in zip(W[i],W[k]))
                            for i,k in zip(u,v)) for u,v in combinations(C,2))
        assert (mass[j] == 1) == separated
        if len(C)>1:
            assert mass[j] <= 1-delta**a/2
    return labels, mass, score, ties, size

def correct(W,C):
    # Q(y) is proportional to the winning likelihood. Split ties uniformly.
    n=len(C[0])
    Y, winners, L = {}, {}, 1
    for y in words(len(W[0]),n):
        w = [lik(W,x,y) for x in C]
        m = max(w)
        if m:
            Y[y] = m
            winners[y] = tuple(x for x,v in zip(C,w) if v==m)
            L = lcm(L,len(winners[y]))
    X, joint = Counter(), []
    for y,c in winners.items():
        wt = Y[y]*(L//len(c))
        for x in c:
            X[x]+=wt
            joint.append((x,y,wt))
    assert set(X)==set(C) and len(set(X.values()))==1
    return (F(sum(Y.values()),len(C)*denom(W)**n),entropy(Y),joint,
            any(len(c)>1 for c in winners.values()))

def check(W,C,A,K,cp):
    Pc,hy,joint,has_tie = cp
    n,a,M,q = len(C[0]),len(A),len(C),len(W)
    lab,s,score,ties,size = local(W,K)
    counts = Counter(lab[act(x,A)] for x in C)
    hp = entropy(counts)
    ell = fsum(v*log2(size[j]) for j,v in counts.items())/M
    r = a*log2(M)/n
    assert ell-TOL<=r<=hp+ell+TOL
    # The inverse-entropy RHS is checked in its forward form.
    bad = sum(v for j,v in counts.items() if size[j]>1)
    t = bad/M
    assert r<=entropy({0:bad,1:M-bad})+(1-t)*log2(q)+t*log2(q**a-q)+TOL
    # Exact version of the entropy inequality after multiplying by n*M.
    # Python's convention 0**0=1 represents the empty factor.
    good = M-bad
    assert (M**(a*M)*good**(n*good)*bad**(n*bad)
            <= M**(n*M)*q**(n*good)*(q**a-q)**(n*bad))
    # Exact power comparisons avoid irrational fractional exponents.
    assert Pc**(a*M) <= prod(s[j]**v for j,v in counts.items())
    uz, jz, jcnt, zcnt = Counter(),Counter(),Counter(),Counter()
    for x,y,w in joint:
        u,z = act(x,A),act(y,A)
        j = lab[u]
        uz[u,z]+=w
        jz[j,z]+=w
        jcnt[j]+=w
        zcnt[z]+=w
    total=sum(jz.values())
    assert all(v*M==counts[j]*total for j,v in jcnt.items())
    for (j,z),v in jz.items():
        assert score[j,z]>0
        # The local conditional law really splits every tie uniformly.
        assert all(uz[u,z]*len(ties[j,z])==v for u in ties[j,z])
    hz,hzj = entropy(zcnt),entropy(jz)-hp
    assert hy*a/n <= min(hz,r+hzj-ell)+TOL
    d = denom(W)**a
    D = fsum((v/total)*log2((v*size[j]*d)/(jcnt[j]*score[j,z]))
             for (j,z),v in jz.items())
    I = hz-hzj
    assert D>=-TOL and I>=-TOL
    assert -a*log2(float(Pc))/n+TOL >= D+max(0,r-ell-I)
    return (has_tie, r>1+TOL and r<=2+TOL, bad>0, Pc==1 and M>1)

def run(W, lengths):
    c = Counter()
    b,delta = overlap(W)
    for n in lengths:
        seen = {}
        for G in transitive(n):
            wins=list(windows(n,G))
            if not wins:
                continue
            for C in orbits(len(W),n,G):
                if C not in seen:
                    seen[C] = (correct(W,C),{})
                cp, cache = seen[C]
                for A,K,largest in wins:
                    if (A,K) not in cache:
                        cache[A,K]=check(W,C,A,K,cp)
                    ties,strip,active,perfect = cache[A,K]
                    c['cases']+=1
                    c['maximal_nontrivial']+=int(largest and len(C)>1)
                    c['proper_local']+=int(not largest)
                    c['ties']+=ties
                    c['binary_strip']+=int(len(W)==2 and strip)
                    c['perfect_nontrivial']+=perfect
                    c['zero_common_pairwise']+=int(not b and delta>0)
                    c['overlap']+=int(any(0<len(set(A)&set(act(g,A)))<len(A) for g in G))
    local.cache_clear()
    return c

def product_test(W):
    # Disjoint blocks. Use all unordered pairs of labels, with their two orders.
    K = transitive(2)[0]
    D = list(orbits(len(W),2,K))
    _,_,score,_,size = local(W,K)
    Y = words(len(W[0]),2)
    d = denom(W)**2
    ct=0
    for i,j in combinations_with_replacement(range(len(D)),2):
        labels = sorted({(i,j),(j,i)})
        C = tuple(u+v for h,k in labels for u in D[h] for v in D[k])
        p = correct(W,C)[0]
        rhs = sum(max(F(score[h,z]*score[k,t],d*d*size[h]*size[k])
                      for h,k in labels) for z,t in product(Y,repeat=2))/len(labels)
        assert p==rhs
        ct+=1
    local.cache_clear()
    return ct

BSC10=((9,1),(1,9))
BSC25=((3,1),(1,3))
TRI=((1,1,0),(0,1,1),(1,0,1))
SPLIT=((2,0),(0,2),(1,1))
CHANNELS={
    'BSC10':BSC10, 'BSC25':BSC25, 'asym':((9,1),(3,7)),
    'Z':((4,0),(1,3)), 'BEC':((3,0,1),(0,3,1)), 'blind':((1,1),(1,1)),
    'ternary':((8,1,1),(1,8,1),(1,1,8)), 'triangle':TRI, 'split':SPLIT,
    'ternary_asym':((4,1,1),(0,5,1),(4,2,0)),
}
def main():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    total,pcases=Counter(),0
    for name,W in CHANNELS.items():
        c=run(W,range(2,6))
        if len(W)==2:
            assert c['maximal_nontrivial']==496
        print(name, 'beta,delta:',*(str(v) for v in overlap(W)), 'cases:',c['cases'],
              'maximal/nontrivial:',c['maximal_nontrivial'], flush=True)
        total.update(c)
        pcases+=product_test(W)
    print('Main:',sorted(total.items()))
    print('Two-block ML identities:',pcases)
    all_rows=[r for r in words(2,3) if sum(r)]
    support=Counter()
    kinds=Counter()
    for rows in product(all_rows,repeat=3):
        W=tuple(tuple((6//sum(r))*x for x in r) for r in rows)
        b,d=overlap(W)
        kinds['common' if b else 'pairwise_only' if d else 'separated_pair']+=1
        support.update(run(W,[3]))
    assert sum(kinds.values())==343
    print('Row-uniform ternary supports:',sorted(kinds.items()))
    print('Support sweep:',sorted(support.items()))
    print('Total labelled tests (two suites, with possible repeats):',
          total['cases']+support['cases'])
    assert overlap(TRI)==(0,F(1,2)) and overlap(SPLIT)==(0,0)
    print('PASS')
if __name__=='__main__':
    main()
