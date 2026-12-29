"""Exact output certificate for at most two or three active outputs at one input.
All checks use integers. Put two.json, three.json and verify_four.py in this directory.
"""
from pathlib import Path
from collections import defaultdict
import json
from verify_four import prove_psd, check, reduce_word

jobs=[('two',11,[(1,-1,(0,2)),(2,0,()),(2,1,())]),
      ('three',9,[(2,-1,(0,2)),(3,0,(2,)),(3,1,(0,2))])]
def verify(data,price,cases):
    case=data['anchor']
    m,frozen,extra=cases[case]
    # The common ordinary labels are numbered 0,...,m-1 internally.
    # -1 is the distinguished output. In the first two-output case the
    # endpoints share one extra ordinary label. Otherwise they are distinct.
    def special(z):return 5 if price==11 else 5+z
    P=[]
    for z in range(4):
        labels=list(range(m))
        if z in extra:labels.append(special(z))
        if z!=frozen:labels.append(-1)
        proj={k:{((z,k),):1} for k in labels[:-1]}
        proj[labels[-1]]={():1,**{((z,k),):-1 for k in labels[:-1]}}
        P.append(proj)
    twice=defaultdict(int)
    for i,j,w in [(0,2,-1),(0,3,3),(1,2,3),(1,3,3)]:
        for a,p in P[i].items():
            for b,q in P[j].items():
                cost=0 if a==b else 2 if -1 in (a,b) else price
                for x,c in p.items():
                    for y,d in q.items():twice[x+y]+=w*cost*c*d
    def expand(word):
        # Polynomial terms carry an exponent of a primitive m-th root.
        out={((),0):1}
        for z,g in word:
            check(z in range(4) and g in range(-1,m))
            if g==-1:check(z in extra)
            terms=defaultdict(int)
            for a in ([special(z)] if g==-1 else range(m)):
                for p,x in P[z][a].items():
                    for (w,k),c in out.items():
                        t=reduce_word(w+p)
                        if t is not None:
                            terms[t,(k+(0 if g==-1 else a*g))%m]+=c*x
            out=terms
        return out
    L=defaultdict(int)
    check(len(data['words'])==len(data['gram'])==min(2,m))
    for words,M in zip(data['words'],data['gram']):
        check(len(words)==len(M) and max(map(len,words))<=2)
        print('case',case,'order',len(M),'rank',prove_psd(M))
        V=list(map(expand,words))
        for i,row in enumerate(M):
            for j,c in enumerate(row):
                for (u,p),x in V[i].items():
                    for (v,q),y in V[j].items():
                        k=reduce_word(u[::-1]+v)
                        if k is None:continue
                        fac=2 if p==q else -2 if m==2 else -1
                        L[k]+=c*x*y*fac
    den=data['denominator']
    check(type(den)==int and den>0)
    print('nonzero coefficients',sum(v!=0 for v in L.values()))
    for w,c in twice.items():L[w]-=2*den*m*c
    check(not any(L.values()))

if __name__=='__main__':
    for name,price,cases in jobs:
        data=json.loads(Path(__file__).with_name(name+'.json').read_text())
        check([d['anchor'] for d in data]==list(range(len(cases))))
        for d in data:verify(d,price,cases)
        print('All identities at price',str(price)+'/2','verified in projection coordinates.')
