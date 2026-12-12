"""Finite part of Theorem 1. Only the standard library is needed.
All coordinates here are integers relative to the left tested site.
Set membership represents an actual zero, except for free sets.
"""
from fractions import Fraction
from math import comb

def test_gap(d, W, G, expected):
    endpoints = {0,d}
    def near(A,r):
        return {x+delta for x in A for delta in (-r,r)}
    T = {i for i in W if {i-1, i+1, i-2, i+2} <= W}
    def allowed(A):
        return all(j-i not in G for i in A for j in A if i<j)
    def free(A,B):
        return T - near(A,1) - near(B,2)
    candidates = [set()]
    for j in sorted(W-near(endpoints,2)):
        candidates += [a|{j} for a in candidates if allowed(a|{j})]
    left = [a for a in candidates if allowed(free(a,endpoints))]
    right = [b for b in candidates if allowed(free(endpoints,b))]
    valid = [(a,b) for a in left for b in right if not near(a,1)&b]
    result = len(candidates),len(left),len(right),len(valid)
    assert result==expected and not valid and len(W)<=18
    print("Gap",d," -> candidates, U, Y, valid pairs",result)
    return T

for d,margin,g,expected in [
    (8,3,{2},(440,55,230,0)),
    (5,5,{2,8},(529,64,49,0)),
    (11,3,{2,5,8},(556,16,16,0))]:
    assert test_gap(d,set(range(-margin,d+margin+1)),g,expected)==set(range(-margin+2,d+margin-1))

# The paper's translation argument covers every larger d == 2 (mod 3).
for d in (14,17,20,101):
    W = set(range(-3,6))|set(range(d-5,d+4))
    T = test_gap(d,W,set(range(2,d,3)),(556,32,36,0))
    assert T==set(range(-1,4))|set(range(d-3,d+2))
    for x in range(-3,6):
        for y in range(-5,4):
            h=d+y-x
            assert h>=4 and ((h in range(2,d,3)) == (x-y in (3,6,9)))

# Four blocks. On equal classes the pairs of X sites are disjoint.
for c in range(3):
    chosen = [6+c+9*i for i in range(96)]
    assert {i%3 for i in chosen}=={c}
    assert min(chosen)>=6 and max(chosen)+6<900
    assert len({i+s for i in chosen for s in (-3,3)})==192
u=Fraction(sum(comb(96,h) for h in range(60,97)),2**96)
v=Fraction(sum(comb(96,h)*3**(96-h) for h in range(36,97)),4**96)
loss=8*(Fraction(24,2**96)+3*(u+v))
assert loss<Fraction(330,1000)
print("Exact binomial union bound below 0.330. Decimal:",float(loss))

# Deterministic upper bounds in Section 5.
order=[2,8,5]+list(range(11,3600,3))
assert set(order)==set(range(2,3600,3)) and len(order)==1200
assert 5*(len(order)-1)<=6000 and 16000-5*(len(order)-1)>=9599
assert 2**7+1<=2**8 and 16000*8==128000
assert 4*comb(18,2)==612 and 1+(2**19)*612*3<=2**30
assert 128000+30*(len(order)-1)<=164000
assert 2*(2+3*comb(3600,2)*(2**164000+2))<=2**170000
print("Rounding checks passed.")

