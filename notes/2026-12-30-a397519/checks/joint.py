"""Two-output certificate for Theorem 22. Python >= 3.10, integers only.
A mask column is encoded by a 1. Interior coordinates in this file may be negative.
"""
from functools import lru_cache
from itertools import product
from closure import B

def renumber(start):
    q=[start]
    rows=[]
    for i in q:
        for j in B[i]:
            if j>=0 and j not in q:q.append(j)
        rows.append(tuple(q.index(j) if j>=0 else -1 for j in B[i]))
    return rows

A=renumber(6)
assert len(A)==15
def run(s,n,src=0,first=1):
    for i in range(first,first+n):
        src=A[src][int(i in s)]
        if src<0:return -1
    return src

def factor():
    # Forgetting any prefix can only relax the condition. Also check deletion.
    for start in range(15):
        q=[(start,0)]
        seen=set(q)
        for i,j in q:
            for c,x in enumerate(A[i]):
                if x<0:continue
                for d in range(c+1):
                    y=A[j][d]
                    assert y>=0
                    if (x,y) not in seen:
                        seen.add((x,y))
                        q.append((x,y))
    assert all(A[j][1]<0 for _,j in A if j>=0)
    print("factor, deletion, isolation PASS")

def G(s):
    def att(d):return {i+t for i in s for t in (d,-d)}
    a=att(2)
    return {i-1 for i in a if i-2 in a and i-1 not in a}

@lru_cache(None)
def ok(window):
    return int(3 in G({i for i in range(7) if window>>(6-i)&1}))

@lru_cache(None)
def step(row):
    i,x,v=row
    result=[]
    for b,j in enumerate(A[i]):
        if j<0:continue
        X=2*x+b
        for c in range(1+ok(X)):
            V=2*v+c
            bit=int(bool(X&64) and ok(V))
            result.append((bit,(j,X%64,V%64)))
    return result

def follow(Q,b):
    return frozenset(nxt for s in Q for w,nxt in step(s) if w>=b)

def background():
    root=frozenset({(0,0,0)})
    for _ in range(13):root=follow(root,0)
    states=[(0,root)]
    seen=set(states)
    tests=0
    for i,Q in states:
        for b,j in enumerate(A[i]):
            if j<0:continue
            R=follow(Q,b)
            tests+=1
            assert R
            if (j,R) not in seen:
                states.append((j,R))
                seen.add((j,R))
    print("coupled backgrounds",len(root),"initial entries",len(states),
          "product states",tests,"edges")

P={1,3,6,8,13,18,20,25,27}
Q=P-{13}
V={0,2,7,9,17,19,24,26}
W=V|{12,14}
tags=[P|{i} for i in (10,16,23)]
core=[{10,13,18},{8,13,16},{3,8,13,20,23}]
def shift(s,d):return {i+d for i in s}
def compatible(s,t,d):
    return all((i in s)==(i-d in t) for i in range(d+1,28))

def block():
    assert V<=G(P)
    assert Q<=G(V) and tags[2]<=G(W)
    assert all(run(t,27)==-1 for t in core)
    assert run(Q|{-2},30,first=-2)==-1
    start=[]
    for i in range(15):
        if run(Q,27,i)>=0:
            assert run(Q,27,i)==run(P,27,i)==1
            start.append(i)
    print("valid pre-states",start)
    assert all(run(Q|{j},27)==-1 for j in (2,4,5,7,9,24,26))
    # Enumerate every allowed extension in the editing zone.
    extras=[j for j in range(1,28) if j not in Q and run(Q|{j},27)>=0]
    count=0
    for subset in product((False,True),repeat=len(extras)):
        x=Q|{j for j,y in zip(extras,subset) if y}
        if run(x,27)>=0:
            assert all(10<=j<=23 for j in x-Q)
            count+=1
    # Distant changes in the first relay cannot remove an outside site.
    # Test all seven-bit contexts. The replaced columns of V are 0...26.
    cases=0
    for i in (-3,-1,29):
        for bits in product((False,True),repeat=7):
            v={i+j-3 for j,b in enumerate(bits) if b}
            if i not in G(v):continue
            for repl in (V,W):
                assert i in G((v-set(range(27)))|repl)
                cases+=1
    # For inner sites the only extra restrictions on V are -1,27,29 absent.
    for bits in product((False,True),repeat=3):
        extra={i for i,b in zip((-2,28,30),bits) if b}
        assert Q<=G(V|extra) and tags[2]<=G(W|extra)
    print("possible local parent words",count,"outside contexts",cases)
    # At t+2 every site in P stays. The only optional sources for 10 and 16
    # in the intervening row are 12 and 14.
    for site,hit in [(10,12),(16,14)]:
        assert not {site-1,site+1}&P
        assert {site-2,site+2}-(shift(P,-2)|shift(P,2))=={hit}
    for l in [12,14]:
        assert l not in (shift(P,-2)|shift(P,2))
    for k in (24,26):
        for u,v in product((V,W),repeat=2):
            assert all((i in u)==(i-k in v) for i in range(k,27))
        pp=P|shift(P,k)
        assert run(pp,27+k)>=0 and V|shift(V,k)<=G(pp)
    assert [d for d in range(1,27) if compatible(Q,Q,d)]==[24,26]
    # If two distinct tag windows overlap, each core avoids the sites
    # which the other window changes. Hence no new false tag can arise.
    pairs=[]
    for i,j,d in product(range(3),range(3),range(1,27)):
        if compatible(tags[i],tags[j],d):
            assert not (core[i]&shift(tags[j]-Q,d))
            assert not ((tags[i]-Q)&shift(core[j],d))
            pairs.append((i,j,d))
    print("tag overlaps",len(pairs),"exceptional",
          [p for p in pairs if p[2] not in (24,26)])

def exact_weight():
    pattern=''.join(str(int(i in Q))for i in range(1,28))
    states=[(0,0)]
    E=[]
    for i,l in states:
        row=[]
        for b,j in enumerate(A[i]):
            if j<0:continue
            w=pattern[:l]+str(b)
            h=max(r for r in range(27) if w.endswith(pattern[:r]))
            if (j,h) not in states:states.append((j,h))
            row.append((states.index((j,h)),int(w==pattern)))
        E.append(row)
    # Ordered ring Z[sqrt(2)]. Test the Collatz ratios with exact signs.
    def pos(a,b):
        if a>=0 and b>=0:return a+b>0
        if a<=0 and b<=0:return False
        return a*a>2*b*b if a>0 else 2*b*b>a*a
    def advance(v):
        out=[]
        for row in E:
            a=b=0
            for j,m in row:
                x,y=v[j]
                if m:x,y=2*y,x
                a+=x;b+=y
            out.append((a,b))
        return out
    v=[(1,0)]*len(states)
    for _ in range(260):v=advance(v)
    low=15754449610528556
    scale=10**16
    for (a,b),(x,y) in zip(v,advance(v)):
        assert pos(scale*x-low*a,scale*y-low*b)
        assert pos((low+1)*a-scale*x,(low+1)*b-scale*y)
    # log2 bounds via integer powers with rigorous rational log remainder.
    from fractions import Fraction as F
    def lograt(x):
        y=(x-1)/(x+1)
        assert 0<y<1
        L=2*sum(y**(2*i+1)/(2*i+1)for i in range(34))
        return L,L+2*y**69/69/(1-y*y)
    a=lograt(F(low,scale))[0]/lograt(F(2))[1]
    b=lograt(F(low+1,scale))[1]/lograt(F(2))[0]
    assert F(655759353972652,10**15)<a<b<F(655759353972653,10**15)
    print("weighted graph",len(E),"states",sum(map(len,E)),"edges",
          low,"to",low+1,"over",scale)
    print("log2 in (0.655759353972652,0.655759353972653)")

if __name__=='__main__':
    factor()
    background()
    block()
    exact_weight()

