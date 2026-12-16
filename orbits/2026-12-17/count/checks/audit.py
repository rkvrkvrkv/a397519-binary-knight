"""Finite consistency tests and extra numerical certificates. Standard library only."""
from itertools import product, permutations, combinations
from functools import lru_cache
from math import prod,log2
from fractions import Fraction as F
from collections import Counter
from abelian import S, lg, info, show, binary_h, factors, ceildiv, spectrum

def permute(x,g):return tuple(x[i] for i in g)
def all_groups(n):
    permutations_n=tuple(permutations(range(n)))
    initial=frozenset([permutations_n[0]])
    todo=[(initial,())]
    seen={initial}
    while todo:
        G,gens=todo.pop()
        yield G
        for g in permutations_n:
            if g in G:continue
            gg=gens+(g,)
            D=set(G)
            # Close by right multiplication from the identity.
            stack=[permutations_n[0]]
            D=set(stack)
            while stack:
                x=stack.pop()
                for h in gg:
                    z=permute(x,h)
                    if z not in D:
                        D.add(z)
                        stack.append(z)
            D=frozenset(D)
            if D not in seen:
                seen.add(D)
                todo.append((D,gg))

def audit_overlap(W,n):
    X=list(product(range(len(W)),repeat=n))
    Y=list(product(range(len(W[0])),repeat=n))
    den=sum(W[0])**n
    likes={x:tuple(prod(W[a][b] for a,b in zip(x,y)) for y in Y) for x in X}
    O=set()
    groups=list(all_groups(n))
    assert len(groups)==[1,1,2,6,30,156][n]
    for G in groups:
        for x in X: O.add(frozenset(permute(x,g) for g in G))
    @lru_cache(None)
    def split(C):
        # Optimal success of each message with uniformly shared ML ties.
        xs=sorted(C)
        weights=Counter()
        total=0
        for w in zip(*(likes[x] for x in xs)):
            m=max(w)
            total+=m
            if m:
                v=F(m,w.count(m))
                for x,z in zip(xs,w):
                    if z==m:weights[x]+=v
        assert sum(weights.values())==total
        return {x:weights[x]/den for x in xs}
    pc={}
    for A in O:
        vals=set(split(A).values())
        assert len(vals)==1
        pc[A]=vals.pop()
    tested=strict=0
    for A,B in combinations(O,2):
        if not A&B:continue
        C=A|B
        u=split(C)
        e=sum(u.values())/len(C)
        bounds=[min(pc[D] for D in (A,B) if x in D) for x in C]
        assert all(u[x]<=pc[D] for D in (A,B) for x in D)
        limit=sum(bounds)/len(C)
        assert e<=limit
        # The layer split only needs thresholds just above actual orbit sizes.
        for t in (1,len(A)+1,len(B)+1):
            large=max([pc[D] for D in (A,B) if len(D)>=t]+[F(0)])
            assert e<=large+F(2*(t-1),len(C))
        tested+=1
        strict+=int(e<limit)
    return len(O),tested,strict

def rotations(shape):
    g=list(product(*(range(d) for d in shape)))
    ix={h:i for i,h in enumerate(g)}
    return [tuple(ix[tuple((a+c)%d for a,c,d in zip(h,k,shape))] for h in g) for k in g]

def separate(shape,p):
    # Independent check: direct ordered pair sum, no orbit reductions.
    b=prod(shape)
    T=rotations(shape)
    X=list(product(range(2),repeat=b))
    q=p.numerator
    d=p.denominator
    wt=[q**i*(d-q)**(b-i) for i in range(b+1)]
    den=b*d**b
    h=0.
    square=0
    for x in X:
        weights=[]
        rows=[permute(x,g) for g in T]
        for y in X:
            w=sum(wt[sum(u!=v for u,v in zip(row,y))] for row in rows)
            weights.append(w)
        assert sum(weights)==den
        h-=sum(w/den*log2(w/den) for w in weights if w)
        square+=sum(w*w for w in weights)
    v=(1-2*p)**2
    exact=F(square,den*den)-1
    # Compute element orders by iterating the corresponding permutation.
    total=F()
    for g in T:
        i=g[0]
        order=1
        while i:
            order+=1
            i=g[i]
        total+=(1+v**order)**(b//order)
    assert total/b-1==exact
    hn=-float(p)*log2(float(p))-float(1-p)*log2(float(1-p))
    j=h/(b*len(X))-hn
    l,r=info(shape,p)
    assert abs(j-(l+r)/(2*S))<2e-11

def pair_law(q,t):
    # Global linear map F_q -> F_q^t. Two distinct inner words share a seed.
    # Enumerate binary seed blocks and the map. A different seed stays uniform
    # for every fixed map because each action is a permutation.
    blocks=list(product(range(2),repeat=q))
    seeds=list(product(blocks,repeat=t))
    def act(x,j):return x[j:]+x[:j]
    def image(x,a,u):return tuple(act(v,i*u%q) for v,i in zip(x,a))
    cnt=0
    for u,v in permutations(range(q),2):
        freq=Counter()
        for a in product(range(q),repeat=t):
            first=[image(x,a,u) for x in seeds]
            second=[image(x,a,v) for x in seeds]
            assert set(first)==set(second)==set(seeds)
            freq.update(zip(first,second))
        for x in seeds:
            O=set(product(*({act(z,j) for j in range(q)} for z in x)))
            assert all(freq[x,y]*len(O)==q**t for y in O)
            cnt+=1
    return cnt

def endpoint_certificates():
    p=F(1,10)
    l,r=binary_h(p)
    a,b=info((3,),p)
    print('p=.1, 3-pulse single-orbit rate:',show((4*a//3,ceildiv(4*b,3))))
    print('p=.1, mixed abelian upper witness:',show((S-r-ceildiv(4*b,3),S-l-4*a//3)))
    p=F(1,100)
    z=4*p*(1-p)
    # upper bound on z^(2/3) by dyadic bisection
    x,y=0,S
    while y-x>1:
        m=(x+y)//2
        if m**3*z.denominator**2 > S**3*z.numerator**2:y=m
        else:x=m
    assert F(x,S)**3<=z**2<=F(y,S)**3
    r0=(S-lg(S+y,S)[1])*3//5
    r1=ceildiv((S-lg(S+x,S)[0])*3,5)
    l,r=binary_h(p)
    bound=(S-r-r1,S-l-r0)
    assert bound[1]*10**9<414348426*S
    print('p=.01, common block-permutation achievable inner limit:',show((r0,r1)))
    print('p=.01, common-group upper witness:',show(bound))

def main():
    if not __debug__:raise RuntimeError('Assertions required')
    ct=0
    for name,W in [
        ('BSC',((9,1),(1,9))),('Z',((4,0),(1,3))),('BEC',((3,0,1),(0,3,1))),
        ('blind',((1,1),(1,1))),('asym',((4,1),(2,3))),
        ('triangle',((1,1,0),(1,0,1),(0,1,1))),
        ('split',((2,0),(0,2),(1,1)))]:
        nmax=5 if len(W)==2 and len(W[0])==2 else 4
        for n in range(2,nmax+1):
            o,num,strict=audit_overlap(W,n)
            print(name,'n',n,'orbits',o,'overlapping pairs',num,'strict',strict,flush=True)
            ct+=num
    print('Total overlapping pairs:',ct)
    # Failure of arbitrary deterministic tie-breaking for individual words.
    # 01 and 10 on BSC(1/10) tie at 00 and 11. Always favoring 01 gives
    # 99/100 and 81/100, while splitting gives 9/10 for each.
    assert F(99,100)>F(9,10)>F(81,100)
    tot=0
    for b in range(2,9):
        for shape in factors(b):
            for p in (F(1,10),F(1,4)):
                separate(shape,p)
                tot+=1
    print('Direct ordered-pair and exact second-moment checks:',tot)
    print('Conditional pair laws:',sum(pair_law(q,t) for q,t in [(2,3),(3,2),(5,1)]))
    endpoint_certificates()
    print('PASS')
if __name__=='__main__':main()
