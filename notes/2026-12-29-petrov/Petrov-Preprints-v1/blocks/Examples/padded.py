"""Generate and validate concrete disjoint swaps and enumerate all balanced
block sizes for three examples from the main report.
Python 3.10+, standard library.
"""
from collections import defaultdict, Counter
from itertools import product
from pathlib import Path
import sys


def require(ok, *data):
    if not ok:
        raise ValueError(data)


P = [(4,0,0,0),(0,3,1,0),(0,0,3,1),(0,0,0,4),(1,1,1,1)]


def check_subsets(n):
    counts = [9,12,8,7,n-36]
    possible=set()
    for chosen in product(*(range(c+1) for c in counts)):
        if all(sum(x*y for x,y in zip(chosen,col))==sum(chosen) for col in zip(*P)):
            possible.add(sum(chosen))
    require(possible==set(range(n-35))|set(range(36,n+1)))
    return sorted(possible)


def generate(n):
    seq=[r for r,c in zip(P, [9,12,8,7,n-36]) for _ in range(c)]
    common=[[(i,c,t) for c in range(4) for t in range(r[c])] for i,r in enumerate(seq)]
    count=[0]*4
    vertices={}
    for row in common[:36]:
        for e in row:
            c=e[1]
            vertices[e]=(c,count[c]//4)
            count[c]+=1
    require(count==[36]*4)
    flow=defaultdict(list)
    for label in range(4):
        mate={}
        def add(i,seen):
            for e in common[i]:
                v=vertices[e]
                if v in seen:
                    continue
                seen.add(v)
                if v not in mate or add(mate[v][0],seen):
                    mate[v]=e
                    return True
            return False
        for i in range(36):
            require(add(i,set()),'incomplete matching',i)
        for e in mate.values():
            i,c,t=e
            flow[c,label].append(e)
            common[i].remove(e)
    swaps=[]
    for c in range(4):
        for d in range(c+1,4):
            require(len(flow[c,d])==len(flow[d,c])==9)
            swaps.extend(zip(flow[c,d],flow[d,c]))
    for i in range(n):
        for j in range(i+1,n):
            swaps.append(((i,4+i,j),(j,4+j,i)))
    return swaps


def verify(n,swaps):
    initial={}
    for i in range(n):
        r=P[0 if i<9 else 1 if i<21 else 2 if i<29 else 3 if i<36 else 4]
        for c in range(4):
            for t in range(r[c]):
                initial[i,c,t]=i
        for t in range(n):
            initial[i,i+4,t]=i
    require(Counter(c for _,c,_ in initial)==Counter({c:n for c in range(n+4)}))
    final=initial.copy()
    seen=set()
    for a,b in swaps:
        require(a!=b and a in initial and b in initial and a not in seen and b not in seen)
        seen.update((a,b))
        final[a], final[b]=initial[b],initial[a]
    require(set((i,e[1]) for e,i in final.items())==set(product(range(n),range(n+4))))
    return len(final)-len(seen)


if __name__=='__main__':
    for n in (36,47,63):
        possible=check_subsets(n)
        if len(sys.argv)>1 and sys.argv[1]=="--check":
            encoded=(Path(sys.argv[2])/f'swaps{n}.csv').read_text()
        else:
            swaps=generate(n)
            encoded='owner1,color1,index1,owner2,color2,index2\n'+''.join(
                ','.join(map(str,a+b))+'\n' for a,b in swaps)
            if len(sys.argv)>1:
                (Path(sys.argv[1])/f'swaps{n}.csv').write_text(encoded)
        decoded=[tuple(map(int,line.split(','))) for line in encoded.splitlines()[1:]]
        fixed=verify(n,[(r[:3],r[3:]) for r in decoded])
        print(f"PASS n={n} k={n+4} swaps={len(decoded)} fixed={fixed} balanced subset sizes {possible}")
