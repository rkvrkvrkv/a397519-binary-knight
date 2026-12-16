"""Binary erasure comparison. Uses only integer and rational operations.
For each input, list the shifts consistent with the positions that survive.
Then enclose the Bernstein coefficients of the conditional information.
"""
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import comb,prod
from abelian import S,lg,factors,show
from hashlib import sha256

@lru_cache(None)
def counts(shape):
    b=prod(shape)
    A=list(product(*(range(d) for d in shape)))
    ix={v:i for i,v in enumerate(A)}
    shifts=[[ix[tuple((x+y)%d for x,y,d in zip(z,h,shape))] for z in A] for h in A]
    N=1<<b
    mask=N-1
    seen=set()
    out=[[0]*(b+1) for _ in range(b+1)]
    weights=[i.bit_count() for i in range(N)]
    # For each observed subset S, remove its last bit to get a smaller subset.
    parent=[(v&(v-1),(v&-v).bit_length()-1,b-weights[v]) for v in range(1,N)]
    possible=[mask]*N
    for x in range(N):
        if x in seen:continue
        X=[sum(((x>>idx)&1)<<i for i,idx in enumerate(g)) for g in shifts]
        orbit=set(X)|{v^mask for v in X}
        assert not (orbit&seen)
        seen.update(orbit)
        m=len(orbit)
        ok=[sum(1<<j for j,v in enumerate(X) if not ((x^v)>>i)&1) for i in range(b)]
        out[b][b]+=m
        for obs,(p,i,e) in enumerate(parent,1):
            t=possible[p]&ok[i]
            possible[obs]=t
            out[e][weights[t]]+=m
    assert len(seen)==N
    for k,row in enumerate(out):
        assert row[0]==0 and sum(row)==N*comb(b,k)
    return tuple(tuple(r) for r in out)

@lru_cache(None)
def coeff(g):
    b=prod(g)
    H=counts(g)
    def term(k,i):
        return F(sum(H[k][j]*lg(b,j)[i] for j in range(1,b+1)),b*comb(b,k)*(1<<b))
    return [(term(k,0),term(k,1)) for k in range(b+1)]
def blend(a,b,t):
    return tuple((1-t)*x+t*y for x,y in zip(a,b))
def split(v,t):
    l,r=[],[]
    while v:
        l.append(v[0])
        r.append(v[-1])
        v=[blend(x,y,t) for x,y in zip(v,v[1:])]
    return l,r[::-1]
def val(v,t):return split(v,t)[0][-1]
def elevate(v,n):
    while len(v)<=n:
        d=len(v)
        v=[v[0]]+[blend(v[k],v[k-1],F(k,d)) for k in range(1,d)]+[v[-1]]
    return v
def sub(v,w):
    n=max(len(v),len(w))-1
    return [(x-z,y-u) for (x,y),(u,z) in zip(elevate(v,n),elevate(w,n))]
def floorall(v,depth=0):
    lo=min(x for x,y in v)
    if lo>0:return lo,1
    assert depth<14
    l,r=split(v,F(1,2))
    a,k=floorall(l,depth+1)
    b,j=floorall(r,depth+1)
    return min(a,b),k+j
def bound(v,h):
    return floorall(split(v,h)[0])
def enclosure(v):
    x,y=v
    return show((x.numerator//x.denominator,-((-y.numerator)//y.denominator)))
def main():
    if not __debug__:raise RuntimeError('Assertions required')
    h=F(3,5)
    A,B=coeff((5,)),coeff((7,))
    assert val(B,h)[0]>F(lg(14)[1],14)
    print('J7(3/5)',enclosure(val(B,h)), '> log2(14)/14')
    groups=[g for b in range(2,14) for g in factors(b)]
    assert len(groups)==17
    print('Comparison to J5 on [0,3/5], excluding orders 5,7.')
    for g in groups:
        if g in [(5,),(7,)]:continue
        gap,num=bound(sub(A,coeff(g)),h)
        print(g, 'cells',num,'gap >', (gap*10**10//S-1), 'x 10^-10',sha256(repr(counts(g)).encode()).hexdigest()[:14],flush=True)
    D=sub(A,B)
    # D'(e) is strictly negative on [1/2,3/5].
    left=F(1,2)
    assert bound(D,left)[0]>0
    d=len(D)-1
    negder=[(x*d,y*d) for x,y in sub(D[:-1],D[1:])]
    interval=split(split(negder,h)[0],left/h)[1]
    margin,num=floorall(interval)
    print('Upper bound on derivative over [1/2,3/5]',enclosure((-margin,-margin)),'cells',num)
    l,r=F('0.5790113409806'),F('0.5790113409807')
    assert val(D,l)[0]>0 and val(D,r)[1]<0
    print('Unique crossing: 0.5790113409806 < e0 < 0.5790113409807')
    for p in (F(1,10),F(1,2),F(3,5)):
        f=val(A if p<l else B,p)
        print('e',p,'J',enclosure(f),'cost',enclosure(((1-p)*S-f[1],(1-p)*S-f[0])))
    # Direct ordered enumeration without orbit reduction or subset recursion.
    for b in range(2,9):
        for g in factors(b):
            A=list(product(*(range(d) for d in g)))
            N=1<<b
            P=[[A.index(tuple((x+y)%d for x,y,d in zip(u,v,g))) for u in A] for v in A]
            H=[[0]*(b+1) for _ in range(b+1)]
            for x in range(N):
                diffs=[x^sum(((x>>j)&1)<<i for i,j in enumerate(perm)) for perm in P]
                for erased in range(N):
                    H[erased.bit_count()][sum((w&erased)==w for w in diffs)]+=1
            assert tuple(tuple(row) for row in H)==counts(g)
    print('Independent exhaustive mask checks through order 8 passed.')
    print('PASS')
if __name__=='__main__':main()
