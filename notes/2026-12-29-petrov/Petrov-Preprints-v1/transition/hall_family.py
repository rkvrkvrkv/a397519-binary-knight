"""Specialized exclusion for M0 and M1, without the 13-parameter theorem.
Read README.md. Reuses only the geometric subdivision from the ten-vertex
paper, and uses no LP solver. All inequalities are exact. Python 3.10+.
"""
from pathlib import Path
from itertools import permutations, combinations
from collections import Counter
import sys
sys.path.insert(0,str(Path(__file__).resolve().parents[1]/'ten'/'Proof'))
from strict import domains, clip, dot
if not __debug__:
    raise RuntimeError("Run without -O")

def demands(t):
    # In units sk/2, each pair (a,b) means a + b*r, r=1/k.
    return [[(2,-10),(1,-1-2*t),(3,11+2*t)],
            [(0,2),(6,-2),(0,0)],
            [(0,2),(6,-4),(0,2)],
            [(0,2),(0,12),(6,-14)],
            [(0,4),(1,-5+2*t),(5,1-2*t)]]

def region(n, cuts):
    # Eliminate r from p.w >= b*r, for w in the simplex and 0<r<=1/17.
    upper = [((1,)*n,17)]
    lower = [((0,)*n,-1)]
    direct = set()
    for p,b in cuts:
        if b>0: upper.append((p,b))
        elif b<0: lower.append((p,b))
        else: direct.add(p)
    for u,b in upper:
        for l,d in lower:
            c=tuple(b*y-d*x for x,y in zip(u,l))
            if min(c)<0:
                if max(c)<0: return []
                direct.add(c)
    P = [tuple(int(i==j) for j in range(n)) for i in range(n)]
    for c in sorted(direct):
        P = clip(P,c)
        if not P: return []
    # The average of all vertices is positive for every upper bound
    # precisely if each bound is positive at some vertex.
    if not all(any(dot(p,u)>0 for p in P) for u,b in upper): return []
    return P

def run(t):
    D = demands(t)
    req = []
    for m in range(1,6):
        for part in combinations(range(5),m):
            req.append((part,[(sum(D[i][j][0] for i in part),
                              sum(D[i][j][1] for i in part)) for j in range(3)]))
    stats=Counter()
    for name,V in domains():
        stats[name[0]]+=1
        heights = list(name[1:3]) if name[0]=='one' else [name[1]]*len(V)
        assert len(heights)==len(V)
        for i,j in combinations(range(7),2):
            # Two pure A rows consume 12 of the 14 units of A.
            G=[]
            for (X,U),H in zip(V,heights):
                free=U[0] & ~(X[i]|X[j])
                assert free.bit_count()>=2
                if free.bit_count()==2: G.append((X,(free,U[1],U[2]),H))
            if not G: continue
            left=[a for a in range(7) if a not in (i,j)]
            def possible(row,a):
                return all(17*(max((X[a]&U[c]).bit_count() for X,U,H in G)-b)
                           >= (s if s<=0 else 1) for c,(b,s) in enumerate(row))
            ok=[{a for a in left if possible(row,a)} for row in D]
            if not all(ok): continue
            for order in permutations(left):
                if not all(a in o for a,o in zip(order,ok)): continue
                cuts=[]
                for part,R in req:
                    counts=[]
                    for X,U,H in G:
                        mask=0
                        for z in part: mask |= X[order[z]]
                        counts.append([(mask&w).bit_count() for w in U])
                    for c,(b,s) in enumerate(R):
                        p=tuple(v[c]-b for v in counts)
                        if 17*max(p) < (s if s<=0 else 1): break
                        if 17*min(p) < max(s,0): cuts.append((p,s))
                    else: continue
                    break
                else:
                    stats['systems']+=1
                    P=region(len(G),cuts)
                    if P:
                        stats['possible']+=1
                        assert t==1, ("M0 not excluded", name,order,P)
                        assert all(dot(p,[H-1 for _,_,H in G])==0 for p in P), (name,order,P)
    assert (stats['one'],stats['two'],stats['three'])==(720,2018,972)
    assert stats['possible'] == (0 if t==0 else 200)
    print("PASS",t,stats,"no solution" if t==0 else "H=1 forced")

if __name__ == '__main__':
    run(0)
    run(1)

