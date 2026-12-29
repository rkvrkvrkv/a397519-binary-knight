"""Independent check of all *joint exclusions* as CNF.
Run with python-sat. C++ verifies the geometry and all endpoints separately.
Here the variables represent individual row links, never whole bijections.
"""
from itertools import combinations
from pathlib import Path
from pysat.solvers import Solver
from sys import argv

def insist(b):
    if not b:
        raise ValueError("unverified matching exclusion")

def read_clause(line):
    data=list(map(int,line.split()))
    if data[0] in (0,2):
        k=4 if data[0]==0 else 6
        items=list(zip(data[1:k-1:2],data[2:k-1:2]))
        items.extend((p,r) for p,r in zip(data[k+1::3],data[k+2::3]) if p)
        return items
    return list(zip(data[::2],data[1::2]))

def joint(f,rows,amount):
    count=0
    links={}
    cache={}
    formulas=[]
    for _ in range(amount):
        clause=[]
        for pair,moved in read_clause(next(f)):
            if pair not in links:
                l=pair&-pair
                r=pair-l
                x=[i for i,t in enumerate(rows) if t&pair==l]
                y=[i for i,t in enumerate(rows) if t&pair==r]
                insist(len(x)==len(y)>=2)
                edges={}
                for i in x:
                    for j in y:
                        count+=1
                        edges[i,j]=count
                lines=[[edges[i,j] for j in y] for i in x]
                lines+=[[edges[i,j] for i in x] for j in y]
                for line in lines:
                    formulas.append(line)
                    formulas.extend([-a,-b] for a,b in combinations(line,2))
                links[pair]=edges
            if (pair,moved) not in cache:
                # A switch of this subset is blocked if a matched edge
                # has exactly one endpoint in the indicated subset.
                cache[pair,moved]=[v for (i,j),v in links[pair].items()
                                   if ((moved>>i)^(moved>>j))&1]
                insist(len(cache[pair,moved])>0)
            clause.extend(cache[pair,moved])
        insist(clause)
        formulas.append(clause)
    with Solver(name='g4', bootstrap_with=formulas) as s:
        insist(s.solve() is False)

def main(path):
    roots=set()
    c=b=0
    with open(path) as f:
        for line in f:
            *root,t=map(int,line.split())
            insist(len(root)==13 and tuple(root) not in roots and t>0)
            roots.add(tuple(root))
            for _ in range(t):
                *state,z=map(int,next(f).split())
                insist(len(state)==13 and z!=0)
                if z<0:
                    joint(f,state,-z)
                    b+=1
                    c-=z
    print('PASS roots=%d joint=%d clauses=%d' % (len(roots),b,c))
if __name__=='__main__':
    main(argv[1] if len(argv)>1 else Path(__file__).with_name('Petrov-13-4.txt'))
