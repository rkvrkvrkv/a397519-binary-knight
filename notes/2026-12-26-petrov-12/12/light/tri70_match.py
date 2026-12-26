"""Compare exception sets under independent row and column permutations."""
from itertools import permutations, combinations
from collections import Counter
from operator import itemgetter
from pathlib import Path
from sys import argv

col_group=[itemgetter(*s) for s in permutations(range(7))]

def shape(rows):
    groups=[[] for _ in range(7)]
    for w in rows:
        v=max(w)
        if v<6:raise ValueError('missing primary')
        groups[w.index(v)].append(w)
    double=[g for g in groups if len(g)==2]
    light=[i for i,g in enumerate(groups) if len(g)==1]
    if len(double)==6:return ('star',0),160
    if len(double)!=5 or len(light)!=2:raise ValueError('bad primary multiplicities')
    p,q=light
    a=groups[p][0][p]==7
    b=groups[q][0][q]==7
    left=[sum(w[p] for w in g) for g in double]
    t=min(left.count(0),left.count(2))
    exact=[[80,104,104],[80,92,96],[80,80,88]]
    return (int(a)+int(b),t),exact[int(a)+int(b)][t]

def analyze(path):
    catalog={}
    shapes={}
    for line in Path(path).read_text().splitlines():
        record=line.split()
        if len(record) not in (13,14):raise ValueError('unknown format')
        words=[tuple(map(int,r)) for r in record[:12]]
        if not all(len(w)==7 and sum(w)==7 for w in words):raise ValueError('bad row')
        if not all(sum(c)==12 for c in zip(*words)):raise ValueError('bad col')
        if any(x>7 for w in words for x in w):raise ValueError('out of range')
        for x,y,z in combinations(words,3):
            v=sorted([sum(c) for c in zip(x,y,z)],reverse=True)
            if v[0]<=7 and sum(v[:2])<=12 and sum(v[:3])<=17:
                raise ValueError('not exceptional')
        key=min(tuple(sorted(map(perm,words))) for perm in col_group)
        n=int(record[-1])
        tag,expected=shape(words)
        if shapes.setdefault(tag,key)!=key or n!=expected:
            raise ValueError('analytical count differs')
        if catalog.setdefault(key,n)!=n:raise ValueError('inconsistent records')
    if len(catalog)!=10 or len(shapes)!=10:raise ValueError('incomplete orbit list')
    print(Path(path).name,'orbits',len(catalog), 'histogram', sorted(Counter(catalog.values()).items()))
    return catalog

if __name__=='__main__':
    alt=analyze(argv[1])
    orig=analyze(argv[2])
    if not alt or alt!=orig:raise ValueError('different sets')
    print('PASS')
