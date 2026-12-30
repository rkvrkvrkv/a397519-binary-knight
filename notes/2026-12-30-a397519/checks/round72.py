"""Audit of the relative test, representatives and erasure fibres.
Finite checks of separate proof obligations, no assertion about the limit."""
from itertools import product,combinations
from fractions import Fraction as F
import math
assert __debug__
def powers(xs):
    xs=tuple(xs)
    for n in range(len(xs)+1):
        for y in combinations(xs,n):yield y
def downsets(d):
    if not d:
        yield 0; yield 1
        return
    q=list(downsets(d-1))
    for a in q:
        for b in q:
            if a&b==b:yield a|(b<<(1<<(d-1)))
# Under arbitrary conditioning on earlier tested positions, not just independent sites.
r=f=0
for D in downsets(4):
    masks=[i for i in range(16) if D>>i&1]
    if not masks:continue
    for bit in (1,2,4,8):
        for x in masks:
            if x&bit:assert x^bit in masks
    for test in range(1,16):
        for threshold in range(1,test.bit_count()+1):
            n=test.bit_count()
            upper=sum(math.comb(n,i) for i in range(threshold,n+1))
            assert sum((x&test).bit_count()>=threshold for x in masks)*(1<<n)<=upper*len(masks)
            f+=1
    r+=1
print('nonempty hereditary fibres',r,'threshold tests',f)
# Verify a universal choice of kappa with room for rounding: n>=b0/(3w),
# l<=3*k*b0, binom(n,l)>= (n/l)^l. Decoder <=2^((w+2)*l).
for w in range(1,3611):
    assert 9*w*(1<<(w+3))<=(1<<3630)
print('insertion kappa=2^-3630, widths 1..3610 PASS')
# Mixed: one of the two nearest outside starts need not serve the empty cell.
# Group all column cuts relative to the cell, g>=8, cell width up to g/8.
cnt=bad=0; ex=None
for g in range(8,81):
    for w in range(1,g//8+1):
        for a in range(-2*g-1,0):
            for b in range(w,a+2*g+2):
                use=[x for x in (a,b) if -g<=x<=g+w-1]
                if len(use)<2:
                    bad+=1
                    if ex is None:ex=(g,w,a,b,use)
                assert use and all(any(abs(y-x)<=g for x in use) for y in range(w))
                cnt+=1
print('mixed coverings',cnt,'redundant representative cases',bad,'first',ex)
# On a parity track take cells of 3 sites. Include clean compatible starts BEFORE
# thinning. Every empty cell forces both extremes in both neighbouring cells.
cnt=total=0
for mask in range(1,1<<15):
    blocks=[[3*b+x for x in range(3) if (mask>>(3*b+x))&1] for b in range(5)]
    # Can only make more special cells. Test every ordinary choice.
    keep=[]
    for b,row in enumerate(blocks):
        if not row:continue
        if any(not z for z in blocks[max(0,b-1):b+2]):
            keep.append([tuple(sorted({row[0],row[-1]}))])
        else:keep.append([(x,) for x in row])
    for sel in product(*keep):
        P=sum(sel,())
        for a,b in zip(P,P[1:]):
            if b-a>6:
                assert all(not(mask>>x&1) for x in range(a+1,b))
                cnt+=1
        total+=1
print('thinnings',total,'long gaps checked',cnt)
# Distinct ball threshold and ratio for an erasure family indexed by s-subsets.
for s in (1,2,3,7,100):
    assert (2**100)**s//4**(33*s)==2**(34*s)
# A common wrong abstraction, passing to arbitrary subfamilies after a test,
# is false. In a full cube the all-ones word alone has overwhelming excess.
print('subfamily with one vector, 16 bits: excess probability',1,'vs',F(1,2**16))
print('PASS')
