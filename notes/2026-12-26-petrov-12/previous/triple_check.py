"""Independent regeneration and verification for TripleRows §7. Python 3.10+."""
from itertools import combinations, combinations_with_replacement
from collections import Counter
from pathlib import Path
import sys

V=range(12)
pairs=tuple(combinations(V,2))
def insist(v):
    if not v:
        raise ValueError("failed independent check")
def code(h):
    return ''.join(str(h[i][j]) for i,j in pairs)
def rowfill(h, i):
    """All multisets of forward neighbors, with the prefix-order convention."""
    if i==12:
        yield code(h)
        return
    need=6-sum(h[i])
    if need<0:
        return
    later=[j for j in range(i+1,12) if sum(h[j])<6]
    for members in combinations_with_replacement(later,need):
        counts=Counter(members)
        if any(v+sum(h[j])>6 for j,v in counts.items()):
            continue
        if any(all(h[x][j]==h[x][j+1] for x in range(i)) and counts[j]<counts[j+1]
               for j in range(i+1,11)):
            continue
        for j,v in counts.items():
            h[i][j]=h[j][i]=v
        ok=True
        for x in range(i+1):
            if not ok:break
            for y in range(x+1,i+1):
                if h[x][y]:continue
                for z in range(y+1,12):
                    if h[x][z] or h[y][z]:continue
                    for t in V if z<=i else range(i+1):
                        if t not in (x,y,z) and h[x][t]+h[y][t]+h[z][t]!=2:
                            ok=False;break
                    if not ok:break
                if not ok:break
        if ok:
            yield from rowfill(h,i+1)
        for j in counts:
            h[i][j]=h[j][i]=0

def generate():
    for b in combinations_with_replacement(range(4),3):
        for last in combinations_with_replacement(range(3),9-sum(b)):
            types=[{i:2} for i in range(3) for _ in range(1+b[i])]
            size=len(types)
            types.extend({j:1 for j in range(3) if j!=i} for i in last)
            h=[[0]*12 for _ in V]
            for i in range(size):
                label=next(iter(types[i]))
                for j in V:
                    if i!=j:
                        h[i][j]=h[j][i]=types[j].get(label,0)
            if any(sum(h[i])!=6 for i in range(size)):
                continue
            yield from rowfill(h,size)

bits=[1<<i for i in V]
digit=[1<<(5*i) for i in V]
def valid(values):
    # Enumerate independent triples by bit sets, checking all outside
    # degrees in one base-32 identity.
    empty=[sum(bit for bit,u in zip(bits,digit) if not ((row//u)&31))
           for row in values]
    full=sum(digit)
    for x in V:
        a=empty[x] & (-2<<x)
        while a:
            y=(a&-a).bit_length()-1
            a &= a-1
            b=a&empty[y]
            while b:
                z=(b&-b).bit_length()-1
                if values[x]+values[y]+values[z]!=2*(full-digit[x]-digit[y]-digit[z]):
                    return False
                b &= b-1
    return True
def audit(text):
    h=[[0]*12 for _ in V]
    for (i,j),v in zip(pairs,text):
        h[i][j]=h[j][i]=int(v)
    insist(len(text)==66 and all(sum(row)==6 for row in h))
    values=[sum(x*y for x,y in zip(row,digit)) for row in h]
    insist(valid(values))
    edges=[(i,j) for i,j in pairs for _ in range(h[i][j])]
    incidence=[sum(1<<k for k,e in enumerate(edges) if i in e) for i in V]
    def compatible(e,f):
        i,j=e
        if i in f or j in f:
            return True
        for k,l in (f,f[::-1]):
            changed=values[:]
            for a,b,c in ((i,k,j),(j,l,i),(k,i,l),(l,j,k)):
                changed[a]+=digit[b]-digit[c]
            if not valid(changed):
                return False
        return True
    graph=[0]*36
    for i,j in combinations(range(36),2):
        if compatible(edges[i],edges[j]):
            graph[i]|=1<<j
            graph[j]|=1<<i
    forbidden_owners=set()
    forbidden_edges=set()
    for k,link in enumerate(graph):
        for v,star in enumerate(incidence):
            if v not in edges[k] and link&star==star:
                forbidden_owners.add(v)
                forbidden_edges.add(k)
    if not forbidden_owners:
        return 0
    ordinary=sum(1<<k for k,(i,j) in enumerate(edges)
                 if i not in forbidden_owners and j not in forbidden_owners and k not in forbidden_edges)
    cliques=set()
    def check(mask,need,candidates):
        if need==0:
            cliques.add(mask&ordinary)
            return
        while candidates.bit_count()>=need:
            bit=candidates&-candidates
            candidates^=bit
            check(mask|bit,need-1,candidates&graph[bit.bit_length()-1])
    check(0,6,(1<<36)-1)
    # Possible unions of pairwise disjoint projected six-edge sets.
    pool={0}
    for c in cliques:
        pool.update({m|c for m in pool if not m&c})
    insist(ordinary not in pool)
    return 1

if __name__=='__main__':
    data=Path(sys.argv[1] if len(sys.argv)>1 else 'triple.cert').read_text().splitlines()
    actual=sorted(data)
    expected=sorted(generate())
    insist(actual==expected and len(expected)==407)
    exceptions=sum(audit(text) for text in actual)
    insist(exceptions==2)
    print('PASS',len(actual),'graphs,',exceptions,'excluded by partial exact cover')
