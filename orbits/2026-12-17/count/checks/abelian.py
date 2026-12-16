"""Rigorous comparison of regular abelian actions on 0 <= p <= 3/20.
Python 3.10+ standard library. Only integer and rational operations.
"""
from collections import Counter
from fractions import Fraction as F
from functools import lru_cache
from itertools import product
from math import prod
from hashlib import sha256

# Fixed-point directed enclosures of log2 using ln(1+x)-ln(1-x).
S = 1 << 84
M = 30
def ceildiv(x,y): return -((-x)//y)

def unit_nat(x,y):
    # y<=x<=2y. a/c=(x-y)/(x+y)<=1/3.
    a,c=x-y,x+y
    v=a*S//c
    A,C=a*a,c*c
    acc=0
    for i in range(1,2*M,2):
        acc+=v//i
        v=v*A//C
    # Error in each v is <9/8 units. Each division adds <1.
    # After doubling, <5 units per term, plus <1 unit for the omitted tail.
    return 2*acc,2*acc+5*M+1
assert 9*2*S < 8*(2*M+1)*3**(2*M+1)
LN2=unit_nat(2,1)

@lru_cache(maxsize=60000)
def lg(x,y=1):
    assert x>0 and y>0
    if x==y:return 0,0
    k=x.bit_length()-y.bit_length()
    if k>=0:y<<=k
    else:x<<=-k
    if x<y: x*=2; k-=1
    assert y<=x<2*y
    lo,hi=unit_nat(x,y)
    return k*S+lo*S//LN2[1], k*S+ceildiv(hi*S,LN2[0])

def factors(b,previous=1):
    # invariant factors 1<d1|...|dr with product b
    if b==1:
        yield ()
        return
    for d in range(2,b+1):
        if b%d==0 and d%previous==0:
            for tail in factors(b//d,d):
                yield (d,)+tail

@lru_cache(None)
def spectrum(shape):
    # F(x,y) depends only on the two orbit representatives, and is symmetric.
    b=prod(shape)
    A=list(product(*(range(d) for d in shape)))
    ix={v:i for i,v in enumerate(A)}
    shifts=[[ix[tuple((x+y)%d for x,y,d in zip(z,h,shape))] for z in A] for h in A]
    rows=[]
    seen=set()
    for x in range(1<<b):
        if x in seen:continue
        X=tuple(sum(((x>>idx)&1)<<i for i,idx in enumerate(g)) for g in shifts)
        m=len(set(X))
        seen.update(X)
        rows.append((x,X,m))
    assert len(seen)==1<<b
    hist=Counter()
    for i,(x,X,m) in enumerate(rows):
        for j in range(i+1):
            y,_,n=rows[j]
            # Sorted distances retain group multiplicities, even for short orbits.
            D=tuple(sorted((v^y).bit_count() for v in X))
            hist[D]+=m*n*(1 if i==j else 2)
    assert sum(hist.values())==1<<(2*b)
    return tuple(sorted(hist.items()))

def binary_h(p):
    u,v=p.numerator,p.denominator
    if u==0:return 0,0
    a,b=lg(v,u)
    c,d=lg(v,v-u)
    return (u*a+(v-u)*c)//v,ceildiv(u*b+(v-u)*d,v)

@lru_cache(None)
def info(shape,p,deriv=False):
    # First return H(Y|orbit)/b minus binary entropy. For derivative
    # return d H(Y|orbit)/b only, as the h2' term cancels in the difference.
    b=prod(shape)
    u,v=p.numerator,p.denominator
    assert 0<=u and 2*u<=v
    assert not deriv or u>0
    hist=spectrum(shape)
    Y=b*v**b
    wt=[u**i*(v-u)**(b-i) for i in range(b+1)]
    if deriv:
        dw=[wt[i]*(i*v-b*u)*v for i in range(b+1)]
    lo=hi=check=0
    for D,c in hist:
        w=sum(wt[i] for i in D)
        if w==0:continue
        a,z=lg(Y,w)
        m=c*(sum(dw[i] for i in D) if deriv else w)
        check+=m
        if m<0: a,z=z,a
        lo+=a*m
        hi+=z*m
    assert check==(0 if deriv else Y*(1<<b))
    den=b*Y*(1<<b)
    if deriv:
        den*=u*(v-u)
        return lo//den,ceildiv(hi,den)
    h0,h1=binary_h(p)
    return lo//den-h1,ceildiv(hi,den)-h0

def decimal(n,places=12):
    sign='-' if n<0 else ''
    return f'{sign}{abs(n)//10**places}.{abs(n)%10**places:0{places}d}'

def show(i,places=12):
    lo,hi=i
    return '['+decimal(lo*10**places//S,places)+', '+decimal(ceildiv(hi*10**places,S),places)+']'

def compare(shape,left,right,winners,depth=0):
    # Only use decreases in the actual crossover probability argument
    # via degradation. Lower bound winners at right, upper bound at left.
    gap=max(info(g,right)[0] for g in winners)-info(shape,left)[1]
    if gap>0:return 1,gap
    assert depth<22,(shape,left,right)
    m=(left+right)/2
    i,x=compare(shape,left,m,winners,depth+1)
    j,y=compare(shape,m,right,winners,depth+1)
    return i+j,min(x,y)

def delta(p,deriv=False):
    l,r=info((5,),p,deriv)
    a,b=info((7,),p,deriv)
    return l-b,r-a

def crossing():
    # Bound |(J5-J7)''| by 700 on [1/8,3/20]. See manuscript.
    assert F(2*12*3+3,1)/F(7,64)<700
    R=512
    h=(F(3,20)-F(1,8))/R
    assert delta(F(1,8))[0]>0>delta(F(3,20))[1]
    upper=max(delta(F(1,8)+k*h,True)[1] for k in range(R))+ceildiv(700*S*h.numerator,h.denominator)
    assert upper<0
    print('Derivative upper bound <',decimal(ceildiv(upper*10**8,S),8))
    l=F('0.1363828997758')
    r=F('0.1363828997759')
    assert delta(l)[0]>0 and delta(r)[1]<0
    print('Unique crossing: 0.1363828997758 < p0 < 0.1363828997759')

def run():
    if not __debug__: raise RuntimeError('Assertions required')
    assert info((7,),F(3,20))[0]>S//4 # log_2 b / b <= 1/4 beyond 15
    groups=[g for b in range(2,16) for g in factors(b)]
    assert len(groups)==19
    print('Order 1 is trivial. Orders >=16 are excluded by J7(3/20)>1/4.')
    print('Invariant factors | histograms | intervals | lower margin | histogram hash prefix')
    for g in groups:
        if g==(5,):continue
        if g==(7,): count,gap=compare(g,F(0),F(1,8),[(5,)])
        else: count,gap=compare(g,F(0),F(3,20),[(5,),(7,)])
        rows=spectrum(g)
        print(g, len(rows),count, decimal(gap*10**12//S),sha256(repr(rows).encode()).hexdigest()[:14],flush=True)
    crossing()
    print('At p=0.1:')
    p=F(1,10)
    a,b=info((5,),p)
    l,r=binary_h(p)
    print('C',show((S-r,S-l)))
    print('J5',show((a,b)))
    print('mu_ab',show((S-r-b,S-l-a)))
    print('At p=0.01:')
    p=F(1,100)
    a,b=info((5,),p)
    l,r=binary_h(p)
    print('C',show((S-r,S-l)))
    print('J5',show((a,b)))
    print('mu_ab',show((S-r-b,S-l-a)))
    print('PASS')
if __name__=='__main__':run()
