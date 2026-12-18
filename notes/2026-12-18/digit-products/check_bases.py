"""Finite tests of the proof for all pairs of digits in several bases.
Only standard Python 3 is needed. Use normal mode (no -O).
"""
from collections import defaultdict, Counter
from itertools import combinations, product
from math import gcd
import sys

def split(n,b):
    assert n>0
    j=0
    while n % b == 0:
        n//=b
        j+=1
    return j,n

def chains(m,s):
    count=1
    for j in range(min(m,s)):
        a,c=1,2
        for _ in range(len(range(j,m,s))):
            a,c=c,a+c
        count*=a
    return count

def fib(n):
    a,c=0,1
    for _ in range(n):
        a,c=c,a+c
    return a

def test(b,lo,hi,k):
    A=[sum(c*b**j for j,c in enumerate(vals))
       for vals in product((lo,hi),repeat=k) if vals[-1]]
    A.sort()
    assert len(A)==(1<<k if lo else 1<<(k-1))
    mult=Counter(x*x for x in A)
    groups=defaultdict(list)
    for y,x in combinations(A,2):
        mult[x*y]+=1
        g=gcd(x,y)
        groups[x//g,y//g].append((x,y))
    collisions=sum(n*(n-1)//2 for n in mult.values())
    small=total=active=0
    buckets=Counter()
    denominators={}
    squares={x*x for x in A}
    energy=sum((2*r-int(z in squares))**2 for z,r in mult.items())
    assert 0<=energy-(2*len(A)**2-len(A))<=8*collisions
    zeros=0
    for (p,q),sol in groups.items():
        M=len(sol)
        if M<2: continue
        active+=1
        total+=M*(M-1)//2
        u,P=split(p,b)
        v,Q=split(q,b)
        assert gcd(P*Q,b)==1 and P!=Q and min(u,v)==0
        sg=1 if (P-Q)%b==0 else -1
        s=split(abs(P-sg*Q),b)[0]
        t=0
        while b**(t+1)<=p: t+=1
        m=k-t
        assert s>=1 and s<=t+1 and v<=t
        if u or v: zeros+=1
        assert Q%b==sg*P%b
        assert M<=chains(m,s) and M<=fib(k+1)
        assert len({(y//b**v) % b**m for x,y in sol})==M
        for x,y in sol:
            assert x % (b**u)==0 and y % (b**v)==0
            buckets[x,p,v,sg,s]+=1
            assert buckets[x,p,v,sg,s]<=2**(t+2-s)
            key=(x,p,v,sg,s,y//(b**(k-t-2+s)))
            assert key not in denominators
            denominators[key]=q
        if p*p<b**k:small+=M*(M-1)//2
        # Check both child classes at every split of the prefix tree.
        classes=defaultdict(lambda:defaultdict(set))
        for x,y in sol:
            X,Y=x//b**u,y//b**v
            for i in range(k):
                j=i+s
                d=((X//b**j)%b)-sg*((Y//b**j)%b)
                classes[i,Y%b**i][(Y//b**i)%b].add((d,(Y//b**j)%b))
        for (i,prefix),children in classes.items():
            if len(children)==1: continue
            assert len(children)==2 and i+s<k
            a,c=children.values()
            assert len({d for d,y in a})==len({d for d,y in c})==1
            assert next(iter(a))[0]!=next(iter(c))[0]
            assert min(len(a),len(c))==1
        for (x,y),(xx,yy) in combinations(sol,2):
            x0,y0,xx0,yy0=x//b**u,y//b**v,xx//b**u,yy//b**v
            first=lambda z,w: next(i for i in range(k) if (z//b**i)%b!=(w//b**i)%b)
            j=first(y0,yy0)
            assert j==first(x0,xx0)
            def digit(z,i):return (z//b**i)%b
            def signed(z,w,i):
                return digit(z,i)-sg*digit(w,i)
            h=next(i for i in range(k) if signed(x0,y0,i)!=signed(xx0,yy0,i))
            assert h==j+s
    # A collision with a square has only one distinct ratio witness.
    with_square=sum(mult[x*x]-1 for x in A)
    assert total==2*collisions-with_square and collisions<=small<=total
    return len(A)*(len(A)+1)//2,collisions,active,zeros,with_square,max(mult.values())

if __name__=='__main__':
    assert __debug__
    b_max=int(sys.argv[1]) if len(sys.argv)>1 else 12
    k_max=int(sys.argv[2]) if len(sys.argv)>2 else 8
    assert b_max>=3 and k_max>=1
    sums=Counter()
    zero=Counter()
    for b in range(3,b_max+1):
        for lo,hi in combinations(range(b),2):
            for k in range(1,k_max+1):
                out=test(b,lo,hi,k)
                for c in ([sums,zero] if lo==0 else [sums]):
                    c['cases']+=1
                    for key,v in zip(('pairs','collisions','repeated_ratios','shifted_ratios','square_collisions'),out):
                        c[key]+=v
                    c['max_multiplicity']=max(c['max_multiplicity'],out[-1])
    print(f'All bases 3..{b_max}, all digit pairs, k=1..{k_max}',dict(sums))
    print('Of these, one digit zero',dict(zero))
