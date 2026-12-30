"""Independent finite tests for the two-counter comparison.
These test steps of the proof. They do not assume eventual alternation
or generate any extra entries of the sequence.
"""
from itertools import product
from random import Random

def attacks(a,d):
    return a<<d | a>>d

def submasks(mask):
    A=mask
    while True:
        yield A
        if not A:
            return
        A=(A-1)&mask

def track(p,n):
    return sum(1<<j for j in range(p,n,2))

def spread(u, p, k):
    return sum(((u>>i)&1)<<(p+2*i) for i in range(k))

def digits():
    good=bad=0
    for p,k in product(range(2), range(3,10)):
        M=1<<k
        P=track(p,2*k)
        Q=track(1-p,2*k)
        # Zeros in the original numerical digits.
        for u in range(7*M//8+1,M):
            X=P^spread(u,p,k)
            for v in range(M):
                Y=Q^spread(v,1-p,k)
                attack=attacks(X,1)|attacks(Y,2)
                if v>7*M//8:
                    assert attack & (1<<(2*(k-2)+1-p)) == 0
                    bad+=1
                else:
                    good+=1
        if k>=8:
            assert M-2-7*M//8>=M//16
    print('alignment above the final threshold',bad,'excluded,',good,'others')
    assert bad>0

def crossed():
    cases=collisions=gap=0
    # Compare upper projections and the genuine distance-one blockers
    # from the preceding row. Include the two lower interface sites.
    for p,r in product(range(2),range(10,14)):
        X=track(p,r-1)
        n=6
        J=((1<<n)-1)<<(r-1)
        wider=(1<<(r+n))-(1<<(r-2))
        high=J & ~attacks(X,2)
        for U in submasks(wider & ~attacks(X,2)):
            Uhi=U & ~((1<<(r-1))-1)
            for A in submasks(high):
                C=A & attacks(Uhi,1)
                physical=A & attacks(U,1)
                assert physical==C
                tests=sum((A & ~S)==0 and not (S & attacks(Uhi,1))
                          for S in submasks(J))
                allowed=n-A.bit_count()-(J & attacks(Uhi,1)).bit_count()
                assert tests==(0 if C else 1<<allowed)
                if not C:
                    assert allowed>=n-A.bit_count()-2*Uhi.bit_count()
                    for d in range(n+1):
                        if A >> (r-1+d)==0:
                            assert any((A & ~S)==0 and not (S & attacks(Uhi,1))
                                       for S in submasks(((1<<d)-1)<<(r-1)))
                    for s in (0,1):
                        T=track(s,r+n)
                        if (A|Uhi) & ~T == 0:
                            assert not (T & attacks(Uhi,1))
                            gap+=1
                else:
                    collisions+=1
                cases+=1
    print('physical upper tests',cases,'incompatible',collisions,'common parity tests',gap)
    assert gap and collisions

def charge():
    # A model of a single common test after the comparison step.
    # Available high labels are screened on ordinary turns, then
    # completely visible on marked turns belonging to that test.
    # Earlier variants consumed with a restricted middle are charged.
    rng=Random(397519)
    M=256
    checks=bad=delays=0
    for _ in range(300):
        labels=range(rng.randrange(2,7))
        pool={(q,v) for q in labels for v in range(M)}
        hist={}
        # Produce arbitrary early failures of the middle condition,
        # as well as regular consumption of small counter values.
        for q in labels:
            erase=rng.randrange(0,M)
            cut=rng.randrange(0,erase+1)
            for v in range(cut):
                pool.remove((q,v))
                hist[q,v]=(-1,True)
            for v in rng.sample(list(range(cut,M)),erase-cut):
                pool.remove((q,v))
                hist[q,v]=(-1,False)
        picked=[]
        for i in range(rng.randrange(50,600)):
            if not pool:break
            if rng.randrange(3)==0:
                q,v=min(pool)
                if v<=7*M//8:picked.append((q,v,i))
                ok=True
            else:
                q,v=rng.choice(sorted(pool))
                ok=False
            pool.remove((q,v))
            hist[q,v]=(i,ok)
        charges=set()
        for (q,v,a),(q2,v2,b) in zip(picked,picked[1:]):
            assert (q,v)<(q2,v2)
            if q==q2:continue
            local=set()
            for u in range(v+1,M-1):
                moment,early_full=hist[q,u]
                assert moment<b
                if moment<a:
                    assert not early_full
                    bad+=1
                else:
                    assert a<moment<b
                    delays+=1
                local.add((q,u))
            assert len(local)>=M//16 and not local&charges
            charges.update(local)
            checks+=1
    print('increases',checks,'earlier charges',bad,'in-interval charges',delays)
    assert min(checks,bad,delays)>0

if __name__=='__main__':
    if not __debug__:raise RuntimeError('Assertions required')
    digits()
    crossed()
    charge()
    print('counters26 PASS')

