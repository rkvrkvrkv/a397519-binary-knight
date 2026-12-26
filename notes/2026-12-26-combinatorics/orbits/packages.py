"""Exact integer test and minimum for class G-prime. See README.md."""
from math import gcd, comb
from itertools import combinations, product
from functools import lru_cache
import sys
if not __debug__: raise RuntimeError('Run without -O')

def height(d,L):
    if d<1 or L<2: raise ValueError('d >= 1, L >= 2')
    h=0
    while L>1:
        g=gcd(d,L)
        if g==1:return None
        L//=g
        h+=1
    return h

def mass(d,L,a):
    return a*d**(a-1)*sum(comb(a,i)*L**min(i,a-i) for i in range(a+1))//2

def cost(m,N,L,p):
    total=0;Q=0
    for j in range(m):
        Q+=comb(m,j)*p**(m-j)*(L-p)**j
        if Q>=N:break
        total+=N-Q
    return total

def test(d,L,S,verbose=False):
    """For nonempty groups of exceptional widths only."""
    T=gcd(*(mass(d,L,a) for a in S))
    q,p=divmod(T,L)
    assert 2<=p<=L-2
    if verbose: print('S, T, q, p',S,T,q,p)
    if T<L:return False
    for a in S:
        if a%2:continue
        if q<p:return False
        if a==2:continue
        A=mass(d,L,a)
        D=A//(L+1)
        Z=A//T*q-D
        assert D*(L+1)==A and Z*T==D*(q-p)
        need=d**a*sum(comb(a,m)*cost(m,L**(a-m),L,p)
                      for m in range(a//2+1,a+1))
        have=d*(L-p)*Z
        if verbose:print('a, need, have',a,need,have)
        if need>have:return False
    return True

def minimum(d,L):
    t=height(d,L)
    if t is None:return None,[]
    B=tuple(a for a in range(2,t+1) if a*d**(a-1)%L)
    ok=lru_cache(None)(lambda s:test(d,L,s))
    @lru_cache(None)
    def split(S):
        if not S:return ()
        if ok(S):return (S,)
        best=tuple((a,) for a in S)
        for length in range(len(S)-2,-1,-1):
            for tail in combinations(S[1:],length):
                C=S[:1]+tail
                if not ok(C):continue
                ans=(C,)+split(tuple(k for k in S if k not in C))
                if len(ans)<len(best):best=ans
                if len(best)==2:return best
        return best
    groups=split(B)
    return 2+len(groups),groups

def control():
    cases=0
    for m in range(1,5):
        for L in range(2,7):
            for p in range(1,L):
                values=sorted(sum(i>=p for i in v) for v in product(range(L),repeat=m))
                s=0
                for N,w in enumerate(values,1):
                    s+=w
                    assert cost(m,N,L,p)==s
                    cases+=1
    print('cost direct checks',cases)
    for d,L,expected in [(2,3,None),(2,2,2),(2,4,2),(3,9,3),(2,8,4),
            (3,27,3),(6,8,3),(2,16,4),(2,32,5),(6,96,4)]:
        assert minimum(d,L)[0]==expected,(d,L)
    assert not test(2,128,(2,4),True)
    for t in range(3,14):
        d,L=2,2**t
        B=[i for i in range(2,t+1) if i*d**(i-1)%L]
        for j in range(1,min(4,len(B))+1):
            for S in combinations(B,j):
                T=gcd(*(mass(d,L,a) for a in S))
                q,p=divmod(T,L)
                even=[a//2 for a in S if a%2==0]
                if not even:assert test(d,L,S)==(T>=L)
                elif T%(L+1)==0:
                    s=max(even)
                    assert test(d,L,S)==((T//(L+1))**(s+1)>=L**(s-1))
        if t>=5:
            assert test(d,L,(3,4))
    print("PASS arithmetic reductions")
    for d,L in [(2,8),(3,27),(6,8),(6,96),(2,128),(2,1024),(2,4096),(3,729),(10,10000)]:
        print('d,L,t,N,groups',d,L,height(d,L),*minimum(d,L))

if __name__=="__main__":
    if len(sys.argv)==1:control()
    else:
        d,L,*S=map(int,sys.argv[1:])
        if not S: print('t, N, groups (None = infinite)',height(d,L),*minimum(d,L))
        else:
            t=height(d,L)
            assert t and all(2<=a<=t and a*d**(a-1)%L for a in S)
            print('admissible',test(d,L,tuple(S),True))

