#!/usr/bin/env python3
"""Orbit-output entropy certificate at BSC(1/10) for unrestricted coding.
Integer weights and outward rounded logarithms only. Requires certify.py.
"""
from certify import S, neglog
from itertools import product
from math import prod
from collections import Counter
import json

def up(a,b):return -((-a)//b)
def infohigh(row,m,den,n):
    assert sum(row)==den
    return up(sum(a*neglog(a,den*t)[1] for a,t in zip(row,m)),den*n)
def series(q,end):
    lg=neglog(1,q)[1]
    row=[[9,1],[1,9]]
    n=1;m=[1,1]
    H=[infohigh(r,m,10,n) for r in row]
    out=[]
    for depth in range(1,end+1):
        ids=[];d=[];sizes=[]
        for t in product(range(len(m)),repeat=q):
            orb={t[j:]+t[:j] for j in range(q)}
            if min(orb)!=t:continue
            ids.append(t)
            d.append(len(orb));sizes.append(len(orb)*prod(m[i] for i in t))
        assert sum(sizes)==2**(q*n)
        den=10**(q*n)
        H1=[];R=[];checked=0;skips=0
        # The total allowance including this rotation and all higher ones is
        # at most log2(q)/(n(q-1)) per bit.
        for t in ids:
            trivial=up(sum(H[i] for i in t),q)+up(lg,n*(q-1))
            if depth==end and q==2 and trivial*100000<98661*S:
                skips+=1
                H1.append(trivial)
                continue
            checked+=1
            r=[row[i] for i in t]
            if q==2:
                a,b=r
                numer=[(a[i]*b[j]+a[j]*b[i])*k for (i,j),k in zip(ids,d)]
            elif q==3:
                a,b,c=r
                numer=[(a[i]*b[j]*c[l]+a[l]*b[i]*c[j]+a[j]*b[l]*c[i])*k
                       for (i,j,l),k in zip(ids,d)]
            else:raise ValueError("two or three")
            assert all(v%q==0 for v in numer)
            weights=[v//q for v in numer]
            assert sum(weights)==den
            score=infohigh(weights,sizes,den,n*q)
            if depth==end:
                H1.append(score+up(lg,n*q*(q-1)))
            else:
                H1.append(score);R.append(weights)
        n*=q
        m=sizes;row=R;H=H1
        if depth==end:
            assert max(H)*100000<98661*S
            if q==3:
                mean=up(sum(a*b for a,b in zip(m,H)),2**n)
                assert mean*100000<93531*S
                out.append(dict(q=q,n=n,mean_upper=mean/S,top_included=True))
            out.append(dict(q=q,n=n,shapes=len(m),evaluated=checked,pruned=skips,
                            max_including_tail_upper=max(H)/S))
        else:
            assert max(H)*100000<98661*S
            mean=up(sum(a*b for a,b in zip(m,H)),2**n)
            tail=up(lg,n*(q-1)) if q==2 and depth==end-1 else 0
            assert (mean+tail)*100000<93531*S
            out.append(dict(q=q,n=n,shapes=len(m),max_no_tail=max(H)/S,
                            mean_upper=(mean+tail)/S,top_included=bool(tail)))
    return out

if __name__=="__main__":
    if not __debug__:raise SystemExit("Never use -O")
    a=series(2,5);b=series(3,3)
    print(json.dumps(a+b,indent=2))
