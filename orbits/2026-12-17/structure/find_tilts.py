#!/usr/bin/env python3
"""Find rational channel witnesses for the 10 percent crossover comparison.
This optional search uses floating point. The separate checker uses integers only.
"""
import numpy as np
from itertools import product
from scipy.optimize import brentq
from certify import groups
import json

scale=10**12
def tilt(g):
    q=len(g)
    def orbit(x):return sorted({sum(((x>>i)&1)<<pi[i] for i in range(q)) for pi in g})
    tab=np.zeros((1<<q,1<<q))
    for i in range(1<<q):
        orb=orbit(i);tab[i,orb]=1/len(orb)
    results={}
    for i in range(1<<q):
        if min(orbit(i))!=i:continue
        d=np.array([(z^i).bit_count() for z in range(1<<q)])
        W=.1**d*.9**(q-d)
        def aux(t):
            r=W**(1-t);z=(r@tab)**(1/(1-t))
            v=r*z**t
            v/=v.sum()
            return v,float(v@np.log2(v/W)/q)
        if i==0 or i==(1<<q)-1:
            v=W
        elif aux(.99)[1]<.2479:
            v=aux(.99)[0]
        else:
            t=brentq(lambda a:aux(a)[1]-.2479,0,.99)
            v=aux(t)[0]
        fixed=np.rint(v*scale).astype(np.int64)
        fixed[np.argmax(v)]+=scale-fixed.sum()
        assert min(fixed)>0
        results[str(i)]=fixed.tolist()
    return results
if __name__=="__main__":
    print(json.dumps({name:tilt(g) for name,g in groups() if len(g)<=7},separators=(',',':')))
