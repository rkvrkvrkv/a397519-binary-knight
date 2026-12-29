"""Independent exact check of the binary rank n+1 lower bound.
Each disjoint swap has an irrational amplitude allowed, checked by its square.
"""
from fractions import Fraction as F
import sys
if not __debug__:raise SystemExit("Assertions required")
def trial(n):
    t=min(F(1,2),F(4*n,(4*n+1)*(n-1)))
    h=t/4
    a=F(n)
    c=n+1+h/n-t
    u=t*n/(n+1)
    g=c+u-a
    assert n*g+u==n+h and g>2*h
    x=[2*a-u-(i-1)*g if i%2 else u+i*g for i in range(n+1)]
    assert len(set(x))==n+1
    assert x[-1]==(a+h if n%2==0 else a+g-h)
    ranks=[]
    for group,A,H,offset in [(0,a,h if n%2==0 else 0,0),(1,c,h if n%2 else 0,u)]:
        rb=[z-offset for z in x]
        assert all(0<=z<=A-H or A+H<=z<=2*A for z in rb)
        row=[]
        for i,z in enumerate(rb):
            p=A+H;q=A-H
            D=H*z/(z-A) if H else F(0)
            sq=z*(2*A-z)*(1-(H/(z-A))**2 if H else 1)
            assert sq>=0
            P=(z+D)/(2*p);Q=(z-D)/(2*q)
            assert P-P*P==sq/(4*p*p) and Q-Q*Q==sq/(4*q*q)
            assert p*P+q*Q==z
            row.append((P,Q,sq))
        for i,(P,Q,sq) in enumerate(row):
            l=i+1 if i%2==group else i-1
            if 0<=l<=n:
                assert sq>0 and rb[i]+rb[l]==2*A
                assert row[l]==(1-P,1-Q,sq)
            else:assert sq==0
        ranks.extend([sum(z[j] for z in row) for j in (0,1)])
    assert all(r.denominator==1 for r in ranks)
    F0=(u-t)**2
    distance2=1-F(n*n+1,n*(n+1))
    assert distance2==F(n-1,n*(n+1))
    assert F0==t*t/(n+1)**2 and distance2/F0>=F(n**3,4)
    if n<=5: print(n,'loss',F0,'distance^2 lower bound',distance2,'ranks',*ranks)
if __name__=='__main__':
    m=int(sys.argv[1]) if len(sys.argv)>1 else 256
    for n in range(2,m+1):trial(n)
    print('Exact checks of rank n+1 for n=2 through',m,'passed.')

