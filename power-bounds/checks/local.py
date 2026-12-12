"""Local checks for Appendix B."""
from fractions import Fraction

def sets(lo,hi):
    return [frozenset(j for j in range(lo,hi+1) if m>>(j-lo)&1)
            for m in range(1<<(hi+1-lo))]
def clean(A):
    return not any(x+1 in A or x+3 in A for x in A)
def safe(A,B,d):
    return all(x+d not in B and x-d not in B for x in A)
def free(U,V,x):
    return x-1 not in U and x+1 not in U and x-2 not in V and x+2 not in V

# Backward rule at an arbitrary gap d=5, and d>=7 reduced to its first six sites.
# U has no interior points. Only the two endpoints can matter for d=5.
# For d>=7 only the first endpoint matters at the four interior tests.
for d in (5,7):
    n=0
    for A in sets(0,1):
        U={d*x for x in A}
        for V in sets(-2,7):
            if not clean(V) or not safe(U,V,2):continue
            if not free(U,V,0) or not free(U,V,d):continue
            if any(free(U,V,i) for i in range(1,5)):continue
            assert d==5 and {0,5}<=U and {0,5}<=V
            n+=1
    assert (n>0)==(d==5)
    print("Backward rule, gap",d if d==5 else "at least seven",":",n,"local survivors")

# At the edited endpoint, orient the tested direction toward negative sites.
# Backward rule forces the absence of -5 in Y from the absence of -5 in X.
# V contains 0. Check the two simultaneous free positions in the next row.
n=0
for X in sets(-5,2):
    if 0 not in X or -4 in X or -5 in X or not clean(X) or not safe({0},X,2):continue
    for Y in sets(-5,2):
        if not clean(Y) or not safe({0},Y,1) or not safe(X,Y,2):continue
        if -5 in Y:continue
        assert free(X,Y,0) and free(X,Y,-3)
        n+=1
assert n
print("Directional erasure tests:",n)
# A top gap reaching a fixed distance inward.
n=0
for U in sets(-5,0):
    if 0 not in U or not clean(U):continue
    for V in sets(-5,0):
        if 0 not in V or -5 in V or not clean(V) or not safe(U,V,2):continue
        if not free(U,V,-3):
            assert -4 in U
            n+=1
assert n
print("Top gap propagation tests:",n)


assert (Fraction(1,46)-Fraction(1,1024))/4800>Fraction(1,240000)
assert 4*(57*21+3)==4800
print("Rational constants verified.")
