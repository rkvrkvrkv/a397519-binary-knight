#!/usr/bin/env python3
"""Finite checks for the 11-row insertions, proposal erasures and density bound."""
from itertools import product
from fractions import Fraction
from math import comb
from random import Random

def attacks(x,d): return (x << d) | (x >> d)
def sources(x,y): return attacks(x,1) | attacks(y,2)
def legal(x,y,z): return not (sources(x,y) & z)
def bit(a): return a & -a

def insert(v,u,x,g,init=False):
    a=[0]*11
    a[6]=x
    if g & ~attacks(x,2):
        a[5]=a[7]=bit(g & ~attacks(x,2))
    else:
        a[4]=a[8]=bit(g & ~attacks(x,1))
        assert a[4] and x&g
    interior=g&(g<<1)&(g>>1)&(g<<2)&(g>>2)
    if not init:
        if not u&g:
            a[0]=bit(interior & ~sources(v,u))
            assert a[0]
        a[1]=bit(interior & ~sources(u,a[0]))
        assert a[1]
    for j in (2,3,9,10):
        open_bits=g
        for l in range(11):
            if 0<abs(j-l)<=2: open_bits &= ~attacks(a[l],3-abs(j-l))
        a[j]=bit(open_bits)
        assert a[j]
    return a

def independent_check(v,u,x,a,g,init):
    assert a[6]==x
    rows=[v,u]+a
    sets=[{j for j in range(z.bit_length()) if z>>j & 1} for z in rows]
    group={j for j in range(g.bit_length()) if g>>j&1}
    for l in range(2,13):
        for d in (1,2):
            assert not any(abs(j-k)==3-d for j in sets[l] for k in sets[l-d])
        if l >= (5 if init else 2):
            assert (sets[l]|sets[l-1]) & group
    assert group&sets[-1] and group&sets[-2]
    assert all(len(s&group)<=1 for j,s in enumerate(sets) if 2<=j and j!=8)

def trials():
    r=Random(51916)
    n=13
    mask=((1<<n)-1)<<2
    count=[0,0]
    for x in range(1<<(n+4)):
        if not mask&~(attacks(x,1)&attacks(x,2)): continue
        a=insert(0,0,x,mask,True)
        independent_check(0,0,x,a,mask,True)
        count[int(bool(a[4]))]+=1
    print('Initializations, distance two and one',*count)
    m=24
    n=3*m+4
    g=((1<<n)-1)<<2
    tests=sum(1<<(4+3*l) for l in range(m))
    def good(z): return (tests & ~attacks(z,1)).bit_count()*8 >= m
    q=[0,0,0,0]
    for i in range(4000):
        v=r.getrandbits(n+4)
        u=r.getrandbits(n+4)&~attacks(v,2)
        if i%2==0: u &= ~g
        if not good(u) or not good(v) or not (u|v)&g: continue
        x=r.getrandbits(n+4)
        if i%4>=2:
            x=(1<<(n+4))-1
            j=r.randrange(3,n)
            x &= ~((1<<(j-1))|(1<<(j+1)))
        if not g&~(attacks(x,1)&attacks(x,2)): continue
        a=insert(v,u,x,g)
        independent_check(v,u,x,a,g,False)
        q[2*int(bool(a[4]))+int(bool(a[0]))]+=1
    print('Existing groups, four bridge cases',*q)
    assert min(count+q)>0

def injection():
    # Test the counting map for arbitrary original words avoiding the group.
    total=0
    for b in range(6):
        group=31<<b
        for k in range(b+7,b+10):
            preimages={}
            for x in range(1<<(k-1),1<<k):
                if (~x)&group: continue
                z=(1<<(k-2))|(x&((1<<(k-2))-1))
                for s in range(32):
                    y=z&~(s<<b)
                    preimages.setdefault(y,set()).add(x)
                    assert (y|group)==z and y<x
                    total+=1
            assert set(map(len,preimages.values()))=={2}
    print('Shortenings including all insertion choices',total)

def costs():
    for m in range(1,17):
        b=sum(comb(m,h)*3**(m-h) for h in range(m+1) if 8*h<m)
        assert (Fraction(b,4**m))**8 <= (2*Fraction(7,8)**8)**m
    # Rational certificate for a uniform budget, M=320, m_i=M+i, i>=1.
    z=Fraction(1091,1000)
    assert z**8>2
    v=Fraction(7,8)*z
    w=Fraction(918,1000)
    assert 2*w**8>1 and v<1
    cost=44*(v**321/(1-v)+w**321/(1-w))
    p=4*Fraction(3,4)**321
    print('M=320. Certified exception and range-loss upper bounds',float(cost),float(p))
    assert cost<Fraction(1,1000) and p<Fraction(1,10**38)
if __name__=='__main__':
    trials()
    injection()
    costs()
