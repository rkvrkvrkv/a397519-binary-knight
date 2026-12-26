"""Cross-check exact half-block feasibility against independent trail enumeration."""
from functools import lru_cache as memo
from itertools import product, combinations, combinations_with_replacement
from collections import Counter

def plus(a,b): return tuple(x+y for x,y in zip(a,b))
def table(L,n):
    start={(0,)*n}
    for R in L: start={plus(A,B) for A in start for B in R}
    return start

@memo(None)
def pairs(a):
    if not a: return {()}
    # Unused same-owner visits can always be erased as cycles.
    i=a[0]
    out=set()
    for j in range(1,len(a)):
        if j>1 and a[j]==a[j-1]:continue
        edge=((i,a[j]),) if i!=a[j] else ()
        for b in pairs(a[1:j]+a[j+1:]):
            out.add(tuple(sorted(edge+b)))
    return out

@memo(None)
def shrink(E,m):
    deg=Counter(p for xy in E for p in xy)
    if any(deg[j]<v for j,v in enumerate(m)):return set()
    k=next((j for j,v in enumerate(m) if deg[j]>v),None)
    if k is None:return {E}
    # Join two distinct visits at k. Closed trails may be discarded.
    out=set()
    for a,b in combinations([a for a,e in enumerate(E) if k in e],2):
        i,j=sum(E[a])-k,sum(E[b])-k
        add=(tuple(sorted((i,j))),) if i!=j else ()
        F=tuple(sorted(E[:a]+E[a+1:b]+E[b+1:]+add))
        out.update(shrink(F,m))
    return out
@memo(None)
def orientations(E,n):
    return table(({tuple(int(i==j) for i in range(n)) for j in e} for e in E),n)
@memo(None)
def halves(col,n):
    return {tuple(s.count(i) for i in range(n)) for s in combinations(col,len(col)//2)}

def check(n,l,t):
    count=good=graphs=0
    for A in combinations_with_replacement(combinations_with_replacement(range(n),2*l),t):
        C=[sum(c.count(i) for c in A) for i in range(n)]
        m=tuple(min(e%(2*l),-e%(2*l)) for e in C)
        # Feasible assignments into l distinguished slots per color.
        D=table((halves(col,n) for col in A),n)
        off=tuple((a-b)//2 for a,b in zip(C,m))
        X={v for a in D if all(b<=p<=b+e for p,b,e in zip(a,off,m))
           for v in [tuple(p-b for p,b in zip(a,off))]}
        H=set()
        for chunks in product(*(pairs(col) for col in A)):
            H.update(shrink(tuple(sorted(sum(chunks,()))),m))
        Y=set()
        for E in H:
            Y.update(orientations(E,n))
        assert X==Y and H,(A,X,Y,m,H)
        graphs+=len(H)
        good+=len(X)
        count+=1
    print("occupants, half-size, colors",n,l,t,"cases",count,"vectors",good,"graphs",graphs)
    return count,good,graphs

if __name__=="__main__":
    if not __debug__: raise RuntimeError("Run without -O")
    ans=(0,0,0)
    for args in [(3,1,4),(4,2,3),(4,3,2),(5,2,2)]:
        ans=plus(ans,check(*args))
    print("Half PASS",ans)

