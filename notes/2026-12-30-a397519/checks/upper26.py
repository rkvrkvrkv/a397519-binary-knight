"""Independent set implementation for the interface in Theorem 26."""
from itertools import product
if not __debug__:
    raise RuntimeError("Run with assertions enabled")
def N(S,d):return {j for i in S for j in (i-d,i+d) if j>=0}
def subs(S):
    y=list(S)
    for bits in product(range(2),repeat=len(y)):
        yield {j for j,b in zip(y,bits) if b}
R=0
for r,p in product(range(10,14),range(2)):
    J=set(range(r-1,r+5))
    forbidden=N(set(range(p,r-1,2)),2)
    for U in subs(set(range(r-2,r+6))-forbidden):
        high={i for i in U if i>=r-1}
        for A in subs(J-forbidden):
            if A&N(U,1):continue
            R+=1
            X=N(high,1)&J
            assert not X&A
            assert 2**len(J-X-A)==sum(1 for S in subs(J) if A<=S and X.isdisjoint(S))
            for q in (0,1):
                if all(i%2==q for i in U-{r-2}|A):
                    assert {i for i in J if i%2==q}.isdisjoint(X)
            if r-1 in A and r-2 in U:raise RuntimeError('attack hidden at boundary')
assert R==24576-20728
print('second implementation',R,'legal cases')

