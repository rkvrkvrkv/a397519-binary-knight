"""Five live Z labels, <=8 distinct nonconstant masks.
Run 'python3 row8.py' without -O. No dependencies outside standard library.
Pass an input JSON list to recheck particular mask sets after first-stage reduction."""
import sys,json
from pathlib import Path
from itertools import product, combinations, permutations
from collections import Counter
if not __debug__: raise SystemExit("Disable Python optimization")
Z = range(5)
EDGES = list(permutations(Z, 2))
DER = [p for p in permutations(Z) if all(p[x] != x for x in Z)]

def sub(m):
    s=m
    while s:
        if s.bit_count() >= 2: yield s
        s=(s-1)&m

def members(m):
    while m:
        b=m&-m
        yield b.bit_length()-1
        m-=b

def families(n):
    # Distinct masks. A first permutation can be put in one of 3 forms.
    seen=set()
    for p in [(1,2,3,4,0),(1,2,0,4,3),(1,0,3,4,2)]:
        def choices(m,t):
            for vals in combinations(range(8),m):
                Q=tuple(4*v+(2 if t else 1) for v in vals)
                if all(any((v>>x)&1 == t and (v>>p[x])&1 != t for v in Q)
                       for x in range(1,5)): yield Q
        for na in range(2,n//2+1):
            for nb in range(na,n-na+1):
                for A,B in product(choices(na,1),choices(nb,0)):
                    for C in combinations(sorted(set(range(1,31))-set(A)-set(B)),n-na-nb):
                        r=tuple(sorted(A+B+C))
                        if r not in seen:
                            seen.add(r)
                            yield r

def triangle(E,n,omit=None):
    return any(all(E & (1<<(a*n+b)) for a,b in combinations(T,2))
               for T in combinations([i for i in range(n) if i!=omit],3))

def states(P):
    n=len(P)
    def square(A,B):
        return sum(B<<(j*n) for j in members(A))
    M={(x,y):sum(1<<j for j,s in enumerate(P) if s>>x&1 and not s>>y&1)
       for x,y in EDGES}
    if not all(M.values()):return {}
    r={}
    for u,v in EDGES:
        for A,B in product(sub(M[v,u]),sub(M[u,v])):
            E={(x,y) for x,y in EDGES if A&M[x,y] and B&M[y,x]}
            ps=[p for p in DER if p[u]==v and all((x,p[x]) in E for x in Z if x!=u)]
            if ps:r[u,v,A,B]=ps
    while r:
        seen={e:0 for e in EDGES}
        for (u,v,A,B),ps in r.items():
            for p in ps:
                for x,y in enumerate(p):
                    if x!=u: seen[x,y]|=square(B&M[y,x],A&M[x,y])
        R={s:q for s,q in r.items() if not square(s[2],s[3])&~seen[s[:2]]}
        if len(R)==len(r):break
        r=R
    if not r:return {}
    E=0
    for u,v,A,B in r:E|=square(A,B)
    if not triangle(E,n):return {}
    if not all(E & square(M[x,y],M[y,x]) for x,y in EDGES):return {}
    if not all(E & (((1<<n)-1)<<(k*n)) for k in range(n)):return {}
    return r


def final(P):
    # states(P) already retains every actual state, with either orientation.
    r=states(P)
    templates=[(u,v,frozenset(members(A)),frozenset(members(B)),p)
               for (u,v,A,B),ps in r.items() for p in ps]
    G={pair for u,v,A,B,p in templates for pair in product(A,B)}
    M={(x,y):{i for i,t in enumerate(P) if t>>x&1 and not t>>y&1}
       for x,y in EDGES}

    def cover(u,v,A,B,x,y):
        # Actual maxima H for x-y are nonempty. For this choice of H,
        # enlarge the opposite minima to all potential common neighbors.
        for n in range(1,len(M[x,y])+1):
            for choice in combinations(M[x,y],n):
                H=set(choice)
                L={b for b in M[y,x] if all((a,b) in G for a in H)}
                if not H&A or not L&B:continue
                if not all(H&M[z,y] for z in Z if z not in (v,y)):continue
                if not all(L&M[z,x] for z in Z if z not in (u,x)):continue
                return True
        return False

    candidates=[]
    zero={e:set() for e in EDGES}
    for u,v,A,B,p in templates:
        for x,y in enumerate(p):
            if x==u or not cover(u,v,A,B,x,y):continue
            candidates.append((u,v,A,B,p,x))
            zero[x,y].update(product(B&M[y,x],A&M[x,y]))
    for u,v,A,B,p,x in candidates:
        # Every choice of the h activation gives a zero arrow elsewhere.
        if not set(product(A,B))<=zero[u,v]:continue
        # The three remaining row activations give zero arrows as well.
        if all(set(product(B,A))&zero[k,p[k]] for k in Z if k not in (u,x)):
            return True
    return False

def verify(data):
    remaining=[p for p in data if final(p)]
    print('tested',len(data),'remaining',len(remaining),flush=True)
    assert not remaining,remaining[:1]

if __name__=='__main__':
    if len(sys.argv)>1:
        verify(json.loads(Path(sys.argv[1]).read_text()))
    else:
        maps=[tuple(sum((v>>j&1)<<i for i,j in enumerate(p)) for v in range(31)) for p in permutations(Z)]
        def reduced(P):return min(tuple(sorted(t[v] for v in P)) for t in maps)
        for n in range(4,9):
            normal={reduced(P) for P in families(n)}
            classes=sorted(P for P in normal if states(P))
            print(n,'distinct masks, initial orbits',len(normal),'retained by states',len(classes),flush=True)
            verify(classes)
