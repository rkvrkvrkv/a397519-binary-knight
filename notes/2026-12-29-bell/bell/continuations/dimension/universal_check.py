#!/usr/bin/env python3
"""Integer checks for the rank decompositions and endpoint estimates.

No floating point or external dependencies. Prints representative input
counts without allocating Hilbert spaces or populating the Bell matrices.
Optional: python3 universal_check.py [--json] R
"""
import argparse, json, math, random
from fractions import Fraction as F

PRIMES=(2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79,83,89)
SMALL=49*256**24

def largest_power(p,n):
    """Largest p-power, including exponent zero, not exceeding n."""
    a,b=0,n.bit_length()
    while a+1<b:
        m=(a+b)//2
        if p**m<=n: a=m
        else: b=m
    q=p**a
    assert q<=n<p*q
    return q

def factors(h):
    return [largest_power(p,1<<h) for p in PRIMES]

def exps(start,last):
    assert 1<=start<=last
    while start<last:
        yield start
        start*=2
    yield last

def stage_inputs(m):
    return 4*m+16*(m*(m-1)//2)

def power_two(k):
    ranks=[]
    count=1
    for ell in exps(1,k):
        m=min(ell,24)
        ns=[1<<(ell//m+(i<ell%m)) for i in range(m)]
        T=math.prod(ns)
        N=max(ns)
        assert T==1<<ell and (1<<k)%T==0
        # Check exact K_j <= 1024*10^52*2^(43k_j/96).
        assert (N**10*2**(ell//32))**96 <= 1024**96*2**(43*ell)
        old=ranks[-1] if ranks else 1
        assert 2*old**2>=T
        ranks.append(T)
        count+=stage_inputs(m)
    assert count<=1+4512*(1+(k-1).bit_length())
    return count

def labels(n):
    # Arithmetic intervals in sorted order, all quantities rational.
    t=F(1,2*n)
    h=t/4
    L=1+h/n
    return [2*j*L-(2*h if 2*j>n else 0) for j in range(1,n+1)]

def verify_path(n):
    """Check projection equations without ever taking square roots."""
    t=F(1,2*n)
    h=t/4
    L=1+h/n
    path=[2*n-j*L if j%2==0 else (j+1)*L for j in range(n)]
    low=set(sorted(path)[:n//2])
    stops=[]
    for kind in (0,1):
        A=n+kind*(L-t)
        skew=h if n%2==kind else 0
        p,q=A+skew,A-skew
        outside={F(0),2*A}
        stop=outside|({p,q} if skew else set())
        stops.append({v+kind*t for v in stop})
        vals=[x-kind*t for x in path]
        diag=[]
        for x in vals:
            assert 0<=x<=q or p<=x<=2*A
            d=skew*x/(x-A) if skew else 0
            corr=1-(skew/(x-A))**2 if skew else 1
            f2=x*(2*A-x)*corr
            assert f2>=0 and (f2==0)==(x in stop)
            b1,b2=(x+d)/(2*p),(x-d)/(2*q)
            assert p*b1+q*b2==x
            assert b1*b1+f2/(4*p*p)==b1
            assert b2*b2+f2/(4*q*q)==b2
            diag.append((b1,b2,f2))
        taken=set()
        for j in range(1,n):
            if j%2!=kind: continue
            a,b=j-1,j
            assert (path[a] in low)!=(path[b] in low)
            assert min(abs(vals[i]-v) for i in (a,b) for v in stop)>=1
            assert vals[a]+vals[b]==2*A
            assert diag[a][2]==diag[b][2]>0
            assert diag[a][0]+diag[b][0]==1
            assert diag[a][1]+diag[b][1]==1
            assert diag[a][2]/(4*p*p)>=F(j,100*n)
            assert abs(diag[a][0]-diag[b][0])<=4*abs(path[a]-path[b])/n
            taken.update((a,b))
        assert all((i not in taken)==(x in stop) for i,x in enumerate(vals))
    assert min(abs(a-b) for a in stops[0] for b in stops[1])>2*h/8

def spectral_small():
    for n in range(2,81):
        xs=labels(n)
        t=F(1,2*n)
        L=1+t/(4*n)
        expected=sorted(2*n-j*L if j%2==0 else (j+1)*L for j in range(n))
        assert xs==expected and all(v-u>=1 for u,v in zip(xs,xs[1:]))
        for q in range(1,n):
            cuts=sorted({0,n//2,q,n})
            for a,b in zip(cuts,cuts[1:]):
                block=xs[a:b]
                if len(block)==1: continue
                alpha,beta=block[0],block[-1]
                ys=[2*(x-alpha)/(beta-alpha) for x in block]
                assert all(0<=y<=2 and y+z==2 for y,z in zip(ys,ys[::-1]))

def universal(R):
    if R<2: raise ValueError('R must be at least two')
    if R<SMALL: return dict(rank=R,mode='one-group',inputs=5)
    lo,hi=8,R.bit_length()
    while lo+1<hi:
        mid=(lo+hi)//2
        if 49*math.prod(factors(mid))<=R: lo=mid
        else: hi=mid
    h=lo
    N=1<<h
    c=factors(h)
    higher=factors(h+1)
    for i,q in enumerate(higher):
        if 49*(math.prod(c)//c[i])*q>R: break
        c[i]=q
    else: raise AssertionError('expected overflow')
    P=math.prod(c)
    assert P>2*(2*10**4)**2*(h+2)+1
    assert all(N<128*x and x<=2*N for x in c)
    assert 49*P<=R<49*128*P
    # For each coprime pair solve the scalar congruence exactly.
    digits=[(R*pow(P//u,-1,u))%u for u in c]
    z,rem=divmod(R-sum(q*(P//u) for q,u in zip(digits,c)),P)
    assert not rem and 25<=z<6272
    stages=list(exps(8,h))
    prelim=[factors(l) for l in stages]
    total=0
    active=0
    sectors=[]
    for omit in range(-1,24):
        mult=z-24 if omit<0 else 1
        group=c[:]
        if omit>=0:
            group[omit]+=digits[omit]
            active+=int(digits[omit]>0)
        r=math.prod(group)
        total+=mult*r
        assert P<=r<2*P
        ranks=[]
        for ell,p in zip(stages,prelim):
            T=math.prod(p)//(p[omit] if omit>=0 else 1)
            assert r%T==0
            prev=ranks[-1] if ranks else 1
            assert T%prev==0 and (prev**2<<322)>=1<<(23*ell)
            ranks.append(T)
        assert ranks[-1]*128**23>=N**23
        assert max(group)<=4*N
        assert 10**52*max(group)**10<=10**108*R
        sectors.append(dict(copies=mult,dimension=r,final_factors=group,
                            preliminary_targets=ranks))
    assert total==R and N**12<=128**24*R
    # Input count. Marker M, z sectors, 2 per nontrivial split,
    # 3 connector settings per nonanchor leaf, selector settings.
    count=1+z+2*active+3*(z-1+active)
    for n,q in zip(c,digits):
        if not q: continue
        cuts=sorted({0,n//2,q,n})
        count+=1+len(cuts)-1+2*sum(b-a>1 for a,b in zip(cuts,cuts[1:]))
    count+=z*stage_inputs(24)
    count+=len(stages)*((z-24)*stage_inputs(24)+24*stage_inputs(23))
    return dict(rank=R,mode='sectors',h=h,N=N,anchor=P,prime_powers=c,
                selector_sizes=digits,number_of_sectors=z,inputs=count,
                stages=stages,sectors=sectors)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('R',type=int,nargs='?')
    parser.add_argument('--json',action='store_true')
    a=parser.parse_args()
    if a.R is not None:
        plan=universal(a.R)
        if a.json: print(json.dumps(plan,indent=2))
        else: print({k:v for k,v in plan.items() if k!='sectors'})
        return
    assert len(PRIMES)==24 and all(all(p%t for t in range(2,math.isqrt(p)+1)) for p in PRIMES)
    for n in range(2,129): verify_path(n)
    print('Binary path equations and gap constants verified exactly for n=2,...,128.')
    spectral_small()
    print('Sorted spectral intervals and all cuts verified for n=2,...,80.')
    for k in list(range(1,257))+[511,512,513,1000,2400,8000]:
        power_two(k)
    print('Power-of-two endpoint checks passed for 262 bit lengths.')
    rng=random.Random(831212)
    rs=[2,SMALL-1,SMALL,SMALL+1,2**256-1,2**256,10**200+1,2**4096-1]
    for bits in (220,257,500,1024,2048):
        rs.extend(rng.getrandbits(bits-1)+2**(bits-1) for _ in range(10))
    for i,R in enumerate(rs):
        result=universal(R)
        if i<8:
            print(f'bits={R.bit_length()} mode={result["mode"]} sectors={result.get("number_of_sectors",1)} inputs={result["inputs"]}')
    print(f'Universal integer checks passed for {len(rs)} ranks.')
if __name__=='__main__': main()
