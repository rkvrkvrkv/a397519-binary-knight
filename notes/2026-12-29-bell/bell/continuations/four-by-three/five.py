"""Finite check for Five representatives. Run with Python 3.10+.
All records use local S = {0,1,2,3,4}. No input files or dependencies.
A set cap is the only permitted marked edge. Empty forbids all, None allows all.
"""

from itertools import combinations as choose, product
S = frozenset(range(5))

def options(p, B, cap):
    T = S - B - {p}
    lists = [[frozenset(c) | {p} for k in range(len(T)+1)
              for c in choose(T,k) if k < 2 or b is None or B == b]
             for b in cap]
    for L, M in product(*lists):
        if L | M != {p}:
            yield L, M

def allowed(a, b):
    p, B, L, M = a
    q, C, R, N = b
    if p not in C or q not in B:
        return True
    D = ((L-R)-{p}, (M-N)-{p})
    A = ((R-L)-{q}, (N-M)-{q})
    if not any(D) or not any(A):
        return False
    if not B & C or sum(map(len, D+A)) > 2:
        return True
    i, j = int(bool(D[1])), int(bool(A[1]))
    return i != j and (D[i] == A[j] or len((L,M)[i]) == len((R,N)[j]) == 3)

from functools import lru_cache

orders=[a for a in product(range(5),repeat=5) if set(a)==set(range(max(a)+1))]
allr=(1<<len(orders))-1
@lru_cache(None)
def blocks(p,B,L,M):
    """Group all possible local switches by the order of the five shifts."""
    common=L&M
    if len(common)==1:return [(((p,B,L,M),),allr)]
    parts={}
    for i,t in enumerate(orders):
        if any(t[r]<t[p] for r in common):continue
        row=tuple((r,B,L,M) for r in sorted(common) if t[r]==t[p])
        parts[row]=parts.get(row,0)|(1<<i)
    return list(parts.items())
@lru_cache(None)
def compat(u,v):
    return all(allowed(a,b) for a in u for b in v)
def lowbits(mask):
    while mask:
        w=mask & -mask
        yield w.bit_length()-1
        mask ^= w
def check(marked,cap,rule=True,required=allr):
    needs = [(p,frozenset(B)) for p in S for B in choose(S-{p},2)]
    needs += [(p,S-B) for B in marked for p in B]
    rows=[];ids={};choices=[];ranks=[]
    for p,B in needs:
        row=0
        for L,M in options(p,B,cap):
            pool=blocks(p,B,L,M) if rule else [(((p,B,L,M),),allr)]
            for u,rank in pool:
                if u not in ids:
                    ids[u]=len(ids)
                    ranks.append(rank);choices.append(u)
                row|=1<<ids[u]
        rows.append(row)
    ok=[]
    for i,u in enumerate(choices):
        ok.append(sum(1<<j for j,v in enumerate(choices) if compat(u,v)))
    nodes=0
    def visit(rows,R):
        nonlocal nodes
        nodes+=1
        if not rows:return R
        first=min(rows,key=int.bit_count)
        out=0
        for i in lowbits(first):
            if R&ranks[i]:
                rest=[row&ok[i] for row in rows if row!=first]
                if 0 not in rest:
                    out |= visit(rest,R&ranks[i])
                    R &= ~out
                    if not R:break
        return out
    out=visit(rows,required)
    return out,nodes

def edge(s):
    return frozenset(map(int,s))

if __name__ == "__main__":
    if len(orders) != 541:
        raise ValueError("order enumeration")
    x=edge("01")
    for e in ["02","23"]:
        result,nodes=check([x,edge(e)],(None,None),False)
        print("two marks 01 and", e, nodes, result.bit_count())
        if result:
            raise ValueError("two marks survive")

    cases=[("-", "", ""), ("01","01","01"), ("01","02","02"),
           ("01","23","23"), ("01","23","02"), ("01","23","04"),
           ("01","23","24"), ("01","02","12"), ("01","02","03")]
    for h,y,w in cases:
        marks=[] if h=="-" else [x]
        result,nodes=check(marks,(edge(y),edge(w)))
        print(h, y or "-", w or "-", nodes, result.bit_count())
        if (h,y,w)==("01","02","03"):
            survivors=[orders[i] for i in lowbits(result)]
            if len(survivors)!=18 or not all(
                t[1]>t[4] and min(t[2],t[3])<=t[4] for t in survivors):
                raise ValueError("star conclusion")
        elif result:
            raise ValueError("unexpected survivors")
    print("PASS")

