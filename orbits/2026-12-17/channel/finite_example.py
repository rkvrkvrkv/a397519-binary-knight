#!/usr/bin/env python3
"""Independent arithmetic checks of a finite, parity-coupled BSC example."""
from fractions import Fraction as Q
from math import comb
from decimal import Decimal as D, localcontext
from pathlib import Path
import json
from itertools import product

def fmt(q):
    with localcontext() as c:
        c.prec = 30
        return str(D(q.numerator) / D(q.denominator))

def parity_success(n,p):
    return 2*(1-p)**n - (1-(p/(1-p))**2)*(1-p)**(2*n)

def exact_even(n,p):
    # Enumerate outputs after the seed 01 in every pair. Compare to all even words.
    tx = int('01'*n, 2)
    U = [tx ^ sum(((i>>j)&1)*3*4**j for j in range(n)) for i in range(2**n) if i.bit_count()%2==0]
    return sum(max(p**((u^v).bit_count())*(1-p)**(2*n-(u^v).bit_count()) for u in U)
               for v in range(4**n))/len(U)

def generate():
    mask=2**64-1
    state=0x20261216c0de0087
    def rand():
        nonlocal state
        state=(state+0x9e3779b97f4a7c15)&mask
        x=state
        x=((x^(x>>30))*0xbf58476d1ce4e5b9)&mask
        x=((x^(x>>27))*0x94d049bb133111eb)&mask
        return x^(x>>31)
    return [rand()+(rand()<<64) for _ in range(36)]

def main():
    rows=[]; A={}
    for line in Path('enumerator.txt').read_text().splitlines():
        if line.startswith("G "):
            rows.append(int(line.split()[1],16))
        elif line.startswith("A "):
            _,j,z=line.split();A[int(j)]=int(z)
    assert rows==generate()
    assert len(A)==129 and min(A.values())>=0 and A[0]==1 and sum(A.values())==2**36
    n=128
    # Compute rank independently. Compare dual low weights with the actual columns.
    bas={}
    for x in rows:
        while x and x.bit_length() in bas:x^=bas[x.bit_length()]
        if x:bas[x.bit_length()]=x
    assert len(bas)==36
    col=[sum(((r>>j)&1)<<i for i,r in enumerate(rows)) for j in range(n)]
    B=[]
    for j in range(n+1):
        val=sum(w*sum((-1)**h*comb(i,h)*comb(n-i,j-h) for h in range(j+1)) for i,w in A.items())
        assert val >= 0 and val % 2**36 == 0
        B.append(val//2**36)
    assert sum(B)==2**(128-36)
    assert B[1]==col.count(0)
    assert B[2]==sum(x==y for i,x in enumerate(col) for y in col[:i])
    assert B[3]==sum((x^y^z)==0 for i,x in enumerate(col) for j,y in enumerate(col[:i]) for z in col[:j])
    p=Q(1,10)
    for pp in [p,Q(1,3)]:
        for r in range(1,6):
            assert exact_even(r,pp)==parity_success(r,pp)
    # Pairwise error with half of each tie is a valid uniform-tie union bound.
    def pair(w):
        return sum(comb(2*w,h)*p**h*(1-p)**(2*w-h)*(Q(1,2) if h==w else 1)
                   for h in range(w,2*w+1))
    ub=sum(A[w]*pair(w) for w in range(1,n+1))
    bh=sum(A[w]*(4*p*(1-p))**w for w in range(1,n+1))
    assert 0<ub<bh
    m=1024
    r=28
    oldbits=m*len(rows)+r-1
    newbits=oldbits-r
    nbits=2*(m*n+r)
    lower=1-m*ub
    parity=parity_success(r,p)
    # Exact optimum in bits at target 4e-9.
    a1=int("1"*10+"0"*10+"1"*8,2)
    a2=int("0"*10+"1"*10+"1"*8,2)
    weights=[a1.bit_count(),a2.bit_count(),(a1^a2).bit_count()]
    assert weights==[18,18,20]
    assert all(pair(j+1)<pair(j) for j in range(1,28))
    best=m*ub+sum(map(pair,weights))
    assert best < Q(4,10**9) < pair(16)
    assert 28*4 == 7*16
    assert 0<lower*parity<parity<Q(11,100)
    print(json.dumps({
        "method":"Exact rational bounds. Only decimal rendering is rounded.",
        "G_rank":len(bas), "enumerated":sum(A.values()), "minimum_weight":min(j for j in A if j and A[j]),
        "dual_minimum_weight":next(j for j,c in enumerate(B) if j and c),
        "n":nbits,"bits_before":oldbits,"bits_after":newbits,
        "message_bits_retained_percent":fmt(Q(100*newbits,oldbits)),
        "rate_before":fmt(Q(oldbits,nbits)), "rate_after":fmt(Q(newbits,nbits)),
        "best_subgroup_bits_at_4e-9":m*36+2, "best_subgroup_error_upper":fmt(best),
        "best_subgroup_success_lower":fmt(1-best),"next_bit_error_lower":fmt(pair(16)),
        "best_bits_retained_percent":fmt(Q(100*(m*36+2),oldbits)),
        "core_single_error_bound":fmt(ub), "core_single_Bhattacharyya_bound":fmt(bh),
        "original_success_lower":fmt(parity*lower),"original_success_upper":fmt(parity),
        "suborbit_success_lower":fmt(lower), "suborbit_error_upper":fmt(m*ub),
        "suborbit_error_upper_rational":str(m*ub),
        "parity_formula_tests":10, "MacWilliams_integer_and_nonnegative":True
    },indent=2))
if __name__=="__main__":main()
