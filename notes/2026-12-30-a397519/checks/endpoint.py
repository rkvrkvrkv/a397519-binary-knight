"""Exhaustive small tests for Theorem 18. Tested inputs are geometry only."""

from random import Random

def cells(ends):
    return [i for i,n in enumerate(ends) for _ in range(n)]
def test(a,P,side):
    b=[[] for _ in range(a[-1]+1)]
    for i in sorted(P):b[a[i]].append(i)
    S={x[side] for x in b if x}
    for i,x in enumerate(b):
        if not x:continue
        if (i and not b[i-1]) or (i+1<len(b) and not b[i+1]):
            S.update((x[0],x[-1]))
    s=sorted(S)
    n=0
    for i,j in zip(s,s[1:]):
        if a[j]-a[i]>=2:
            assert not P.intersection(range(i+1,j))
            n+=1
    return n
assert test(cells((4,1,1,4,3)),{0,8,6,7},0)==1
cases=widths=0
for ends in [(2,3,2,3,2),(4,1,1,4,3),(2,2,2,2,2,2,2)]:
    a=cells(ends)
    for m in range(1<<len(a)):
        P={x for x in range(len(a)) if m>>x&1}
        for side in (-1,0):
            widths+=test(a,P,side)
            cases+=1
print('retentions',cases,'wide gaps',widths)
# Failure of the one-representative rule if both extrema are not retained.
a=cells((4,4,4)); P={0,3,8}; S={0,8}
assert a[8]-a[0]==2 and 3 in P-S
print('no-edge counterexample',sorted(P),sorted(S))
r=Random(51918)
runs=0
for a in (1,3,51,260):
    for _ in range(2500):
        m0=10**8
        m=m0-r.randrange(0,200)
        initial=m
        rest=loss=0
        for i in range(160):
            if m+a<=m0 and r.randrange(2):
                m+=a+r.randrange(m0-m-a+1)
                rest+=1
            else:
                fee=r.randrange(1,10*a+1)
                m-=r.randrange(fee+1)
                loss+=fee
            assert rest*a<=m0-initial+loss
        runs+=1
print('ledgers',runs)
# Exact quadratic obstruction for simultaneous numerical budgets.
from math import isqrt
for D in range(1,10**5):
    v=isqrt(D-1)+1
    assert (D//v)**2<=D
print('minimum feasible window checks',10**5-1)
print('endpoint PASS')

