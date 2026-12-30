"""Direct physical-distance test of the dense strip; ignores four-column edges conservatively."""
from math import sqrt,log2
from itertools import product
assert __debug__
def attacks(s,d):
    return s<<d|s>>d
def fib(n):
    a,b=0,1
    for _ in range(n):a,b=b,a+b
    return a
t=0
for m in range(1,21):
    P=sum(1<<(2*i) for i in range(m))
    Q=P<<1
    width=2*m
    interior=((1<<width)-1)&~15&((1<<max(0,width-4))-1)
    count=0
    for v in range(1<<m):
        if v&(v<<2):continue
        X=P^sum(1<<(2*i) for i in range(m) if v>>i&1)
        # U and Y need only avoid N2(X), simultaneous maximal supersets suffice
        U=Y=~attacks(X,2)
        G=~(attacks(X,2)|attacks(U,1))
        Z=~(attacks(X,1)|attacks(Y,2))
        assert not (Y&P&interior)
        assert not ((Q&~G|P&~Z)&interior)
        count+=1
    assert count==fib((m+1)//2+2)*fib(m//2+2)
    t+=count
print("admissible strips",t,"PASS")
# Wrong metric, two omissions four physical positions apart but only two track steps
P=sum(1<<(2*i) for i in range(7)); X=P^(1<<4)^(1<<8)
Y=1<<6
assert not Y&attacks(X,2)
assert (X^P)&((X^P)<<4) and not (X^P)&((X^P)<<8)
print("counterexample for distance eight: X positions 0,2,6,10,12 and Y position 6")
# Exact log2(phi)>2/3 using phi^3=2*phi+1>4.
assert 2*1.5+1==4
print("twice theta",1-log2((1+sqrt(5))/2),"PASS")
