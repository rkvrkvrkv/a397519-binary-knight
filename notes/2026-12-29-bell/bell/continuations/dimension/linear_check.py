#!/usr/bin/env python3
"""Exact rational Bell-Linear score and independent small-dimensional checks.

Requires Python 3.10+ and NumPy. By default runs a short verification suite.
To generate one score, use e.g.
    python3 linear_check.py --k 3 --d 2 --export three-bits.json
The JSON gives all nonzero coefficients and ideal matrices, with common
denominators per matrix. Inputs are named, and 'I' means the identity.
The matrix implementation is intentionally for small examples only.
"""
import argparse, json
from collections import defaultdict
from fractions import Fraction as F
import numpy as np

SCALE=20

def dot(x,z):
    return (x&z).bit_count()%2

def generate(k,d,export=None):
    assert 1<=d<=k<=6
    R=2**k
    I=np.eye(R,dtype=np.int64)
    M=SCALE*I
    matrices={'I':M,'M':M}
    form=defaultdict(F)
    def add(c,p,q): form[p,q]+=c
    def mismatch(c,p):
        add(c,p,'I')
        add(c,'I',p)
        add(-2*c,p,p)
    def h(c,p):
        mismatch(c,p)
        if p!='M':
            add(c,p,'I')
            add(-c,p,'M')
            add(c,'I',p)
            add(-c,'M',p)
            mismatch(c,'M')
    def H(c,terms):
        total=sum(abs(a) for a,_ in terms)
        assert not np.any(sum(a*matrices[p] for a,p in terms))
        for a,p in terms:
            h(total*abs(a)*c,p)
            for b,q in terms:
                add(a*b*c,p,q)
    def G(c,p,q,t):
        prod=matrices[p]@matrices[q]
        assert not np.any(prod%SCALE)
        matrices[t]=prod//SCALE
        add(c,p,q)
        add(c,q,p)
        add(-2*c,t,'I')
        for u in [p,q,t]: mismatch(30*c,u)
        for u in [p,q]:
            add(30*c,t,'I')
            add(-30*c,t,u)
            add(30*c,'I',t)
            add(-30*c,u,t)
    def C(c,p,q,parity):
        t='C.'+p+'.'+q
        if parity:
            numerator=3*matrices[p]+4*matrices[q]-M
            assert not np.any(numerator%5)
            matrices[t]=numerator//5
            H(c,[(3,p),(4,q),(-5,t),(-1,'M')])
        else:
            G(c,p,q,t)
            h(c,p)
            h(c,q)
    add(F(1),'M','M')
    w=-F(2**18*R*d*d)
    sizes=[2**(k//d+(i<k%d)) for i in range(d)]
    groups=[]
    step=1
    for i,r in enumerate(sizes):
        group=[]
        for family in ('X','Z'):
            labels=[]
            for x in range(r):
                p=f'{family}{i}_{x}'
                labels.append(p)
                if family=='X':
                    X=I[np.arange(R)^(x*step)]
                else:
                    X=np.diag([(-1)**dot(y,x*step) for y in range(R)])
                matrices[p]=SCALE*(I-X)//2
                h(w/r,p)
            group.append(labels)
            for x,p in enumerate(labels):
                for y,q in enumerate(labels):
                    t='A.'+p+'.'+q
                    G(w/r**2,p,q,t)
                    H(w/r**2,[(1,p),(1,q),(-1,labels[x^y]),(-2,t)])
        for x,p in enumerate(group[0]):
            for z,q in enumerate(group[1]):
                C(w/r**2,p,q,dot(x,z))
        for old in groups:
            for left in old:
                for right in group:
                    for p in left:
                        for q in right:
                            C(w/(d*r*len(left)),p,q,0)
        groups.append(group)
        step*=r
    count=1+sum(2*r+3*r*r for r in sizes)+sum(4*s*t for i,s in enumerate(sizes) for t in sizes[i+1:])
    assert len(matrices)-1==count
    for a in matrices.values():
        assert np.array_equal(a.T,a)
        assert np.array_equal(a@a,SCALE*a)
    score=white=cost=F(0)
    for (p,q),c in form.items():
        a,b=matrices[p],matrices[q]
        score+=c*F(int((a*b).sum()),R*SCALE**2)
        white+=c*F(int(a.trace()*b.trace()),R**2*SCALE**2)
        cost+=abs(c)
    assert form['I','I']==0 and score==1
    assert F(4*(R**2-1),R)<=cost<=1500000000*R*d**3
    def f(r): return F((r-1)*(1629*r-378),8*r*r)
    def g(s,t): return F(229*(s-1)*(t-1)+62*(s+t-2),s*t)
    expect_white=1+w*sum(f(r) for r in sizes)+w/d*sum(g(s,t) for i,s in enumerate(sizes) for t in sizes[i+1:])
    assert white==expect_white,(k,d,white,expect_white)
    print('k',k,'d',d,'R',R,'inputs',count,'nonzero',sum(bool(v) for v in form.values()),
          'cost',cost,'white_noise_threshold',1/(score-white))
    if export:
        data=dict(k=k,d=d,R=R,inputs_per_party=count,
                  coefficients=[[p,q,str(c)] for (p,q),c in sorted(form.items()) if c],
                  ideal_projector_scale=SCALE,
                  ideal_projector_numerators={p:a.tolist() for p,a in matrices.items()},
                  ideal_score=str(score),white_noise_score=str(white),
                  threshold_white_noise_fraction=str(1/(score-white)),
                  coefficient_sum=str(cost))
        with open(export,'w') as fobj: json.dump(data,fobj,indent=2)
    return cost

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--k',type=int)
    parser.add_argument('--d',type=int)
    parser.add_argument('--export')
    argv=parser.parse_args()
    if argv.k:
        if not argv.d: parser.error('supply both --k and --d')
        generate(argv.k,argv.d,argv.export)
        return
    if argv.export or argv.d: parser.error('select one example with --k and --d')
    for k in range(1,5):
        for d in range(1,k+1): generate(k,d)
    generate(5,3)
    print('Exact arithmetic checks passed for all 11 scores.')
if __name__=='__main__': main()
