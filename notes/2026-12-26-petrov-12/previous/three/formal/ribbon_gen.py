"""Translate local.cert to ordinary Lean proofs by finding Hall rectangles.
No trust in the translator is needed to check the generated files.
Usage in formal/: python3 -B ribbon_gen.py
"""
from itertools import combinations, permutations
from pathlib import Path
import sys
HERE=Path(__file__).resolve().parent
sys.path.insert(0,str(HERE.parent))
import local_check as L

def terminal(k,l,C):
    ini=L.root(k,l)
    for D in permutations(C):
        b=tuple(sum(1<<i for i in H) for H in D)
        if L.can_increase(D,k,L.profile(ini)):
            r,s=sorted([2,3,4,7,8,9],key=lambda i:L.row(D,i),reverse=True)[:2]
            return b,r,s
        if L.can_finish(D,k,ini):
            if 0 in D[0]:return b,0,0
            h,=(D[0]&set(range(len(D))))-{1}
            f,=(D[1]&set(range(len(D))))-{0}
            return b,h,f
    return None

def term(k,l,C,done):
    key=L.code(C)
    if key in done:
        return 'exact moveCols '+str(list(key))+' (by decide) '+done[key]
    r=terminal(k,l,C)
    if not r:return None
    b,i,j=r
    return f'exact moveCols {list(b)} (by decide) (endgame {i} {j} (by decide))'

def cover(k,l,C,done):
    x=sorted(C[0]-C[1])
    y=sorted(C[1]-C[0])
    proofs={}
    for i in x:
        for j in y:
            D=(C[0]^{i,j},C[1]^{i,j})+C[2:]
            p=term(k,l,D,done)
            if p:proofs[i,j]=p
    for m in sorted(range(1,len(x)+1),key=lambda q:q*(len(x)+1-q)):
        for A in combinations(x,m):
            for B in combinations(y,len(y)+1-m):
                if all((i,j) in proofs for i in A for j in B):
                    return list(A),list(B),[proofs[i,j] for i in A for j in B]
    raise ValueError('no cover')

def run(k,l,records):
    got={}
    s=['import Ribbon','open Ribbon','set_option maxHeartbeats 1500000',
       'set_option maxRecDepth 8000',f'namespace Ribbon.Game{k}_{l}']
    for z,rec in enumerate(records):
        key=rec[:-2];i,j=rec[-2:]
        b=[key[i],key[j]]+[a for q,a in enumerate(key) if q not in (i,j)]
        name='node'+str(z)
        A,B,proofs=cover(k,l,L.decode(b),got)
        s+=[f'theorem {name} : Win {k} {l} {list(key)} := by',
            f'  apply moveCols {b} (by decide)',
            f'  apply rectangle {A} {B} (by decide) (by decide) (by decide)',
            '  intro x hx y hy',
            '  simp only [List.mem_cons, List.not_mem_nil, or_false] at hx hy',
            '  rcases hx with '+' | '.join(['rfl']*len(A)),
            '  all_goals rcases hy with '+' | '.join(['rfl']*len(B))]
        s+=['  · '+p for p in proofs]
        got[key]=name
    c=L.root(k,l)
    p=term(k,l,c,got)
    s+=[f'theorem start : Win {k} {l} (initial {k} {l}) := by',
        '  '+p,'#print axioms start',f'end Ribbon.Game{k}_{l}']
    (HERE/f'Game{k}_{l}.lean').write_text('\n'.join(s)+'\n')

if __name__=='__main__':
    data={}
    for line in (HERE.parent/'local.cert').read_text().splitlines():
        p=line.split()
        if p[0]=='game':
            k,l=map(int,p[1:]);data[k,l]=[]
        else:data[k,l].append(tuple(map(int,p)))
    assert set(data)=={(k,l) for k in range(9) for l in (5,6)}
    for (k,l),recs in data.items():run(k,l,recs)

