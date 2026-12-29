"""Exact integer checker of supporting planes. Requires only Python >= 3.9."""
from cones import P, types, cones, data, dot, neg, add
from pathlib import Path
from collections import Counter
import json
D=10**6
FULL={3:50,4:20,5:6,6:0,7:-10}
HOLE={3:490,4:24,5:-67,6:-230,7:-230}  # bounds are divided by 10
def key(kind,rays):
    return str(kind)+'/'+','.join('.'.join(map(str,v)) for v in sorted(rays))
def setup(kind,rays):
    d,pts,forms,widths,tests=data(kind)
    signs=[dot(f,add(*rays)) for f in forms]
    for v in rays:
        assert dot(widths,v)>0 and min(v)>=0
        assert all(dot(f,v)>=0 for f in tests)
        for f,s in zip(forms,signs):
            a=dot(f,v)
            assert a*s>=0 and (s!=0 or a==0)
    pairs=[]
    for i,si in enumerate(signs):
        if si>0:continue
        for j,sj in enumerate(signs):
            if sj<0 or si==sj:continue
            X=[add(b,neg(a)) for a,b in zip(pts[i],pts[j])]
            pairs.append((i,j,X,add(*X),si*sj==0))
    return d,widths,pairs
def supports(info,ref):
    d,widths,pairs=info
    assert len(ref)==d and all(type(x)==int for x in ref)
    rows=[]
    for i,j,X,G,option in pairs:
        g=dot(G,ref)
        assert g>0
        v=[0]*d;sq=0
        for x in X:
            a=dot(x,ref)
            if option and 0<=a<=g:continue
            u=(D*a+g//2)//g
            b=(2*u-D)*D
            sq+=u*u
            for k,c in enumerate(x):v[k]+=b*c
        rows.append((i,j,tuple(a-sq*b for a,b in zip(v,G))))
    return rows
WT=[[1+(sum(a!=b for a,b in zip(h,p))==3) if h!=p else 0 for p in P] for h in P]+[[1]*27]
def test(info,rays,rows,h):
    d,widths,pairs=info
    wt=WT[h];v=[0]*d
    for i,j,row in rows:
        a=wt[i]*wt[j]
        if a:
            for k,c in enumerate(row):v[k]+=a*c
    target=HOLE[d] if h!=27 else FULL[d]*10
    return all(10*dot(v,r)>target*D**2*dot(widths,r) for r in rays)
def verify():
    if not __debug__:raise SystemExit('Assertions required')
    refs=json.loads(Path(__file__).with_name('planes.json').read_text())
    counts=Counter()
    for d in range(3,8):
        for kind in types(d):
            for rays in cones(kind):
                info=setup(kind,rays)
                cert=refs.pop(key(kind,rays))
                counts[d]+=1
                cache={}
                for h in range(28):
                    r=cert.get(str(h),cert['default'])
                    if tuple(r) not in cache:cache[tuple(r)]=supports(info,r)
                    assert test(info,rays,cache[tuple(r)],h),(d,kind,h)
    assert not refs
    print('Verified chambers',dict(counts))
    print(sum(counts.values()),'chambers,',28*sum(counts.values()),'checks passed.')
if __name__=='__main__':verify()

