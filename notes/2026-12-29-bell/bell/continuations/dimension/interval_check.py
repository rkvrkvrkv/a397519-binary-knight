"""Independent exact checks of the permutation gadget and label alignment.
These are examples, not a proof of the robust inequalities.
"""
from fractions import Fraction as F
from itertools import product
def ident(n):
    return [[int(i==j) for j in range(n)] for i in range(n)]
def diag(p):
    return [[int(i==j)*v for j in range(len(p))] for i,v in enumerate(p)]
def dot(A,B):
    return [[sum(a*b for a,b in zip(row,col)) for col in zip(*B)] for row in A]
def combine(*terms):
    n=len(terms[0][1])
    return [[sum(c*A[i][j] for c,A in terms) for j in range(n)] for i in range(n)]
def z(i,x):
    return (-1)**((i&x).bit_count())
def test(R):
    m=1<<(R-1).bit_length()
    I=ident(R); checks=0
    assert all([sum(z(i,x)*z(j,x) for x in range(m))==m*(i==j) for i in range(R) for j in range(m)])
    for s in range(R):
        h=[(s-i)%R for i in range(R)]
        X=[I[t] for t in h]
        assert dot(X,X)==I
        for x in range(m):
            P=diag([(1-z(i,x))//2 for i in range(R)])
            Q=diag([(1-z(h[i],x))//2 for i in range(R)])
            E=combine((1,P),(1,Q),(-2,dot(P,Q)))
            V=combine((5,X),(-2,dot(X,E)),(4,P),(-4,Q))
            assert dot(X,P)==dot(Q,X)
            assert V==[list(a) for a in zip(*V)]
            assert dot(V,V)==combine((25,I))
            checks+=1
        for j in range(R):
            assert (h[j]+j)%R==s
    return checks
def gf64(a,b):
    # Polynomial basis for X^6 + X + 1.
    z=0
    while b:
        if b&1:z^=a
        a<<=1
        if a&64:a^=67
        b>>=1
    return z
def field_test():
    assert all(len(set(gf64(x,b) for x in range(64)))==64 for b in range(1,64))
    for a,b in product(range(64),repeat=2):
        c=0
        for i,j in product(range(6),repeat=2):
            if a>>i&1 and b>>j&1:c^=gf64(1<<i,1<<j)
        assert c==gf64(a,b)
def bilinear_test(n=3):
    return min(sum(bool(sum((M>>(i*n+j))&1 for i,j in product(range(n),repeat=2)
        if a>>i&1 and b>>j&1)&1) for a,b in product(range(1<<n),repeat=2))
        for M in range(1,1<<(n*n)))
if __name__=='__main__':
    if not __debug__:raise SystemExit('Enable assertions')
    field_test()
    assert bilinear_test()==16
    print('GF(64) verified for 4096 input pairs. Dimension 3 bilinear worst detection 16/64.')
    for R in range(2,18):print('R',R,'permutation/parity checks',test(R))
    print('PASS')

