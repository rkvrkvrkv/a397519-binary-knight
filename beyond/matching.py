"""Independent finite tests for the compatibility matching theorem. No dependencies."""
from collections import Counter
from itertools import product
from math import sqrt,log2
from functools import lru_cache

def neighborhoods(adj):
    # Image of every subset of left vertices, expressed as a bit mask.
    out=[0]
    for v in adj:out += [t|v for t in out]
    return out

def transpose(adj,r):
    return [sum((1<<i) for i,t in enumerate(adj) if t>>j&1) for j in range(r)]

def match_formula(adj,r,classes=False):
    nl=neighborhoods(adj);nr=neighborhoods(transpose(adj,r))
    left,right=Counter(nl),Counter(nr)
    M=Counter()
    for nbr,v in left.items():
        w=right[nr[((1<<r)-1)^nbr]]
        assert v>=1 and w>=1
        M[v,w]+=1
    assert sum(x*v for (x,y),v in M.items())==1<<len(adj)
    assert sum(y*v for (x,y),v in M.items())==1<<r
    if classes:return M
    return sum(min(x,y)*v for (x,y),v in M.items())

def independent_matching(adj,r):
    # Plain augmenting paths. No closure enumeration.
    a=1<<len(adj);b=1<<r
    neighbors=[[y for y in range(b) if not any((x>>i&1) and y&h for i,h in enumerate(adj))] for x in range(a)]
    used=[None]*b
    def add(x,seen):
        for y in neighbors[x]:
            if y in seen:continue
            seen.add(y)
            if used[y] is None or add(used[y],seen):
                used[y]=x;return True
        return False
    return sum(add(x,set()) for x in range(a))

def paths_adj(k,shifts):
    return [sum(1<<(i+d) for d in set(shifts) if 0<=i+d<k) for i in range(k)]
def path_graph(n,side):
    L=list(range(side,n,2));R=list(range(1-side,n,2))
    return ([sum(1<<j for j,t in enumerate(R) if abs(t-i)==1) for i in L],len(R))

@lru_cache(None)
def fib(n):return n if n<2 else fib(n-1)+fib(n-2)

@lru_cache(None)
def runs(rem,side,first,tail):
    # rem is the sum of 2a+1 over all remaining runs.
    ans=Counter()
    for a in range(1,(rem-1)//2+1):
        u=rem-(2*a+1)
        factor=fib(a+int(first)+int(u==0 and tail))
        if not u:
            ans[(factor,1) if side==0 else (1,factor)]+=1
        else:
            for (A,B),v in runs(u,1-side,False,tail).items():
                ans[(factor*A,B) if side==0 else (A,factor*B)]+=v
    return ans

@lru_cache(None)
def path_classes(n,side=0):
    # side=0 if the first vertex is on the left.
    if n==0:return Counter({(1,1):1})
    c=Counter()
    for i,j in product(range(2),repeat=2):
        c.update(runs(n+2-i-j,(i+side)%2,not i,not j))
    assert sum(x*v for (x,y),v in c.items())==1<<((n+1-side)//2)
    assert sum(y*v for (x,y),v in c.items())==1<<((n+side)//2)
    return c

def combine(a,b):
    c=Counter()
    for (x,y),t in a.items():
        for (u,v),w in b.items():c[x*u,y*v]+=t*w
    return c

def offset_counts(k,s):
    # Residues modulo s. Each gives two paths of opposite orientations.
    c=Counter({(1,1):1})
    for i in range(min(s,k)):
        n=(k-1-i)//s+1
        for side in (0,1):
            c=combine(c,path_classes(n,side))
    return c
def value(c):
    return sum(min(x,y)*n for (x,y),n in c.items())
def root():
    lo,hi=1.9,1.95
    for _ in range(53):
        q=(lo+hi)/2
        if sum(sqrt(fib(n))*q**(-n) for n in range(1,150))>sqrt(q):lo=q
        else:hi=q
    return (lo+hi)/2

def checks():
    n=0
    for l,r in [(1,1),(2,2),(2,3),(3,2),(3,3),(3,4),(4,3),(4,4)]:
        for adj in product(range(1<<r),repeat=l):
            x=independent_matching(adj,r);y=match_formula(adj,r)
            assert x==y,(adj,r,x,y)
            n+=1
    print("All labelled graphs at eight sizes, including 4 x 4:",n)
    for k in range(1,29):
        for side in (0,1):
            a,r=path_graph(k,side)
            assert match_formula(a,r,True)==path_classes(k,side),(k,side)
    print("Path class-size multisets agree through 28 vertices in both orientations.")
    for k in range(1,16):
        for s in range(1,6):
            a=paths_adj(k,(-s,s))
            assert match_formula(a,k,True)==offset_counts(k,s),(k,s)
    print("Two-sided offsets 1 to 5 agree through width 15.")
    q=root();print("q (illustrative decimal)",q, "log2 q", log2(q))
    print("k, maximum for +/-1, maximum for +/-2, first normalized by sqrt(k)/q^k")
    for k in [1,2,3,4,5,6,8,10,12,16,20,24,28,32,36,40]:
        v=value(offset_counts(k,1)); w=value(offset_counts(k,2))
        print(k,v,w,round(v*sqrt(k)/q**k,6),flush=True)
if __name__=="__main__":checks()
