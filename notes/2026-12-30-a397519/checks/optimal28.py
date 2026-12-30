"""Exact bounds and finite preimage checks for R3, supplement 28."""
from fractions import Fraction as Q
from collections import Counter
if not __debug__:raise RuntimeError('Assertions required')
F=[0,1]
for i in range(250):F.append(F[-1]+F[-2])
def logbox(n):
    # Fixed-point repeated squaring with outward rounding.
    e=n.bit_length()-1
    den=1<<200
    a=b=n<<(200-e)
    v=e
    for _ in range(44):
        a,b=a*a//den,(b*b+den-1)//den
        v*=2
        if a>=2*den:
            a,b=a//2,(b+1)//2
            v+=1
        else: assert b<2*den
        assert den<=a<=b<=2*den
    return Q(v,1<<44),Q(v+1,1<<44)
def series():
    r=Q(13,16)
    n=200
    tail=r**(n+1)*((n+1)/(1-r)+r/(1-r)**2)
    A=[Q(0),tail];B=[Q(0),tail]
    for g in range(1,n+1):
        for i,u in enumerate(logbox(F[g])):
            A[i]+=Q(F[g],1<<(g+4))*u
            B[i]+=Q(1,1<<(g+3))*u
    lo,hi=A[0]-B[1],A[1]-B[0]
    assert Q(24923844625,10**11)<lo<hi<Q(24923844626,10**11)
    assert 26598*(logbox(1914606)[1]-logbox(1000000)[0])<100000*lo
    print('loss, gain (display only)',float(A[0]),float(B[0]))
    print('0.24923844625 < Delta < 0.24923844626; pair increment .26598 PASS')
def runs(x,n):
    x &= (1<<n)-1
    while x:
        x>>=(x&-x).bit_length()-1
        l=((x+1)&-(x+1)).bit_length()-1
        yield l
        x>>=l
def prod(seq):
    ans=1
    for z in seq:ans*=z
    return ans
def check(n):
    FUL=(1<<n)-1
    def support(y):return y|2*y
    def maxedge(w):return w&(w>>1)
    def fibre(d):return prod(F[l-1] for l in runs(d,n))
    def mult(d):return prod(F[l+2] for l in runs(~(d|2*d|(d>>1)),n))
    R=Counter(support(maxedge(w)) for w in range(1<<n))
    H=Counter(support(y) for y in range(1<<(n-1)))
    assert H.keys()==R.keys()
    for d in R:assert R[d]==mult(d) and H[d]==fibre(d)
    m=0
    for y in range(1<<(n-1)):
        d=support(y)
        for j in range(n-1):
            if y>>j&1:continue
            v=support(y|1<<j)
            assert R[d]>=R[v] and H[d]<=H[v]
            m+=1
    # Compare every submask probability directly for smaller widths.
    c=0
    if n<=14:
        for w in range(1<<n):
            y=maxedge(w);d=support(y);u=y
            while True:
                z=support(u)
                assert R[z]*H[d]>=R[d]*H[z]
                c+=1
                if not u:break
                u=y&(u-1)
    return 1<<n,m,c
series()
print('vertex masks, single edge additions, direct submask pairs',
      [sum(z) for z in zip(*(check(n) for n in range(1,17)))])
print('optimal28 PASS')
