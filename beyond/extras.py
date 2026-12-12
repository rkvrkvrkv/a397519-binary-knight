"""Finite tests of the extensions. Python standard library only."""
from itertools import product,combinations
from math import sqrt
from functools import lru_cache

def memory(s):
    # Direct minimization under the prohibition in Section 18.
    bits=(1<<s)-1
    low=[0]+[1<<i for i in range(s)]
    actual=[];seen=set()
    for n in range(10):
        for d in low:
            forbid=0
            for v in actual[-s:]:forbid |= v&bits
            x=0
            while x in seen or x&forbid:x+=1
            assert x==(n<<s)+d
            actual.append(x);seen.add(x)
    return actual
for s in range(1,13):
    values=memory(s)
    if s==2:print('Two-lag counterexample:',values[:15])
print("Section 18, ten blocks each, memory lengths 1 through 12.")

def track():
    # Physical ternary digits and phase-specific binary free sets.
    n=5
    vs=list(product(range(3),repeat=n))
    def selected(row,phase):return {i for i,c in enumerate(row) if c==1+((i+phase)%2)}
    def edge(A,d):return {i+j for i in A for j in (-d,d)}
    sites=set(range(n)); cases=0
    for X,Y in product(vs,repeat=2):
        for phase in [0,1]:
            f=sites-edge(selected(X,phase),1)-edge(selected(Y,1-phase),2)
            free={i for i in sites if all(row[j]!=2-((i+phase)%2) for row,d in ((X,1),(Y,2))
                                         for j in (i+d,i-d) if 0<=j<n)}
            assert free==f;cases+=1
    print('Ternary phases checked on',cases,'choices of two preceding rows and phase.')
track()

@lru_cache(None)
def single(old,e):
    return sum(1<<j for j in range(2) if any(old>>i&1 and e>>(i*2+j)&1 for i in range(2)))
def one_lag():
    # Exhaust all binary relations on two low positions. High bits unrestricted.
    count=0
    for e in range(16):
        for h in range(1,5):
            values=[];seen=set();legal=[0]*16
            for t in range(61):
                f=single(values[t-h]&3,e) if t>=h else 0
                x=0
                while x in seen or x&f:x+=1
                seen.add(x);values.append(x)
                for m in range(16):
                    legal[m]+=int(m&f==0)
                    d=2**sum(bool(single(1<<i,e)&m) for i in range(2))
                    assert legal[m]*d>=t+1
                    if t>=m*d:assert m in seen
                    count+=1
    print('One-lag bounds, 16 relations and lags 1 to 4,',count,'checks.')
one_lag()

def additive():
    for b in range(2,10):
        for c in range(1,b):
            for n in range(1200):
                m,r=divmod(n,c)
                summands=[r] if r else []
                a=[[0]*(b-1) for _ in range(2)];i=0
                while m:
                    m,d=divmod(m,b)
                    for h in range(d): a[i%2][h]+=c*b**i
                    i+=1
                for p,row in enumerate(a):
                    for y in row:
                        if y:summands.append(y)
                        i=0
                        while y:
                            y,d=divmod(y,b)
                            assert d==0 or d==c and i%2==p
                            i+=1
                assert len(summands)<=(2 if b==2 else 2*b-1) and sum(summands)==n
    print("Additive splitting verified for every base 2 to 9, every digit, targets 0 to 1199.")
additive()

def differences():
    # Negative-base identity and displayed-leading-bit convention.
    for d in range(-10000,10001):
        x=d;a=b=0;i=0
        while x:
            t=x%2;x=(t-x)//2
            if i%2:b+=t<<i
            else:a+=t<<i
            i+=1
        assert d==a-b and not a&b
        for k in (i+1,i+2):
            M=(1<<k)-1
            y,z=M-b,M-a
            assert y-z==d and y.bit_length()==k==z.bit_length()
    for k in range(1,16):
        M=(1<<k)-1
        for n in range(1<<k):
            a=n&0x5555;b=n&0xAAAA
            assert (M-a)+(M-b)==2*M-n
            assert (M-a)-b==M-n
            for y,m in ((M-a,0x5555),(M-b,0xAAAA)):
                assert not (((1<<y.bit_length())-1-y)&~m)
    print("Signed differences through radius 10000 and reflected sums through 15 bits.")
differences()
