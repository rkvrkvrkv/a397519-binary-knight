#!/usr/bin/env python3
"""All computations use rational or integer arithmetic. Run with assertions enabled."""
from fractions import Fraction as Q
from itertools import product
from math import isqrt
import argparse, csv
if not __debug__:
    raise RuntimeError("Enable assertions")
L=Q(31,10)
a=2*L-1
b=3*L-3
w=[a]*3+[-b]
K=76
W=[Q(15,64)]*3+[Q(19,64)]
u,v,y=Q(-15,2),Q(13),Q(27,2)
h=[[(-L*a-2*u-v if i==j else u) if j<3 else v for j in range(4)] for i in range(3)]
h.append([y,y,y,L*b-3*y])
triples=list(product(range(4),range(4),range(2),range(2)))
def ideal(i,j,x,y):
    alpha=(L-1)/a
    both=Q(1,3) if i==j else ((1+2*alpha)/9 if 3 in (i,j) else alpha**2/3)
    return both if x==y==1 else (Q(1,3)+both if x==y else Q(1,3)-both)
def raw(i,j,x,y):
    return w[i]*w[j]*x*y+h[i][j]*x+h[j][i]*y+K*(i==j and x!=y)
mu={(i,j):sum(raw(i,j,x,y)*ideal(i,j,x,y) for x,y in product(range(2),repeat=2))
    for i,j in product(range(4),repeat=2)}
f={(i,j,x,y):(raw(i,j,x,y)-mu[i,j])/(W[i]*W[j]) for i,j,x,y in triples}
def factors(D):
    if D not in (10000,14000,24000,60000):
        raise ValueError("use a prespecified denominator")
    t={idx:1+(1-s)/D for idx,s in f.items()}
    assert min(t.values())>0
    return t
def average(values,noise):
    return sum(W[i]*W[j]*((1-noise)*ideal(i,j,x,y)+Q(noise)/4)*values[i,j,x,y]
                for i,j,x,y in triples)

def checks():
    assert sum(W)==1 and sum(mu.values())==-L*L
    assert [sum(t) for t in h]==[-L*j for j in w]
    assert average(f,0)==0 and average(f,Q(1))==Q(61761,400)
    assert 2*15+3*a*a+b*b<=2*K and (15-b)**2*5>9*b*b and b*(1+(L-1)/2)<15
    for i,j in product(range(4),repeat=2):
        prob=[ideal(i,j,x,y) for x,y in product(range(2),repeat=2)]
        assert min(prob)>=0 and sum(prob)==1
        assert prob[3]+prob[1]==prob[3]+prob[2]==Q(1,3)
    print("ideal 0, uniform",average(f,Q(1)),"range of f",min(f.values()),max(f.values()))
    scores=[]
    for bits in product(range(2),repeat=8):
        s,t=bits[:4],bits[4:]
        d=sum(W[i]*W[j]*f[i,j,s[i],t[j]] for i,j in mu)
        e=(sum(x*y for x,y in zip(w,s))-L)*(sum(x*y for x,y in zip(w,t))-L)
        assert e+K*sum(x!=y for x,y in zip(s,t))==d
        scores.append(d)
    assert min(scores)==1 and scores.count(Q(1))==3
    print(len(scores),"local pairs,",scores.count(Q(1)),"minimizers, minimum",min(scores))
    for ell in (Q(3),L):
        for m,k in product(range(7),range(3)):
            H=abs((2*ell-1)*m-(3*ell-3)*k-2*ell)/2
            if (m,k)==(2,1):assert H==(ell-1)/2
            elif (m,k)==(4,2):assert H==1
            elif (m,k)==(1,0):assert H==Q(1,2)
            else:assert H>=Q(3,2)
    print("Both endpoint rank classifications passed")

# Outward-rounded bounds. Deducing power uses no calls to floating-point log/exp.
scale=10**22
def ceildiv(x,y):return -((-x)//y)
def invroot_upper(x):
    j=isqrt(scale**2*x.denominator//x.numerator)+1
    assert j*j*x.numerator>=scale**2*x.denominator
    return Q(j,scale)
def powered(q,n,up):
    def div(x,y): return ceildiv(x,y) if up else x//y
    t=div(q.numerator*scale,q.denominator);s=scale
    while n:
        if n&1:s=div(t*s,scale)
        n>>=1
        if n:t=div(t*t,scale)
    return Q(s,scale)
def power_bounds():
    for ppm,D in [(0,10000),(1000,14000),(3000,24000),(5000,60000)]:
        T=factors(D)
        moment=average({i:invroot_upper(z) for i,z in T.items()},Q(ppm,10**6))
        assert moment<1
        n=10000
        while 1000*powered(moment,n,True)>Q(1,20):
            n+=10000
            assert n<50000000
        upper=1000*powered(moment,n,True)
        print("ppm",ppm,"denominator",D,"moment ceiling x 10^10",ceildiv(moment.numerator*10**10,moment.denominator),
              "trials",n,"failure upper ppm",ceildiv(upper.numerator*10**6,upper.denominator))
def export_table(path,D):
    t=factors(D)
    with open(path,'w',newline='') as stream:
        writer=csv.writer(stream)
        writer.writerow(['i','j','x','y','input_probability','ideal_conditional','f','factor'])
        for i,j,x,y in triples:writer.writerow([i+1,j+1,x,y,W[i]*W[j],ideal(i,j,x,y),f[i,j,x,y],t[i,j,x,y]])

def score(path,D):
    t=factors(D)
    counts={}
    with open(path,newline='') as stream:
        r=csv.reader(stream)
        if next(r)!=['i','j','x','y','count']:raise ValueError("header mismatch")
        for a,b,x,y,k in r:
            key=(int(a)-1,int(b)-1,int(x),int(y))
            if key not in t or key in counts or not 0<=int(k)<=10**8:raise ValueError("invalid count")
            counts[key]=int(k)
    if set(counts)!=set(t):raise ValueError("require 64 distinct count rows, including zeros")
    N=sum(counts.values())
    if not 0<N<=10**8:raise ValueError("require 1 to 100 million trials")
    # Positive number (a,e) denotes a times 2**e. Keep the leading 192 bits.
    def chop(a,e=0):
        k=max(0,a.bit_length()-192)
        return a>>k,e+k
    def times(s,t):return chop(s[0]*t[0],s[1]+t[1])
    lower=(1,0)
    for k,n in counts.items():
        p=chop((t[k].numerator<<200)//t[k].denominator,-200)
        while n:
            if n&1:lower=times(lower,p)
            n>>=1
            if n:p=times(p,p)
    a,e=lower
    print("trials",N,"precommitted denominator",D)
    if e>64:bound=1
    elif e < -256:bound=10**12
    else:bound=min(10**12,ceildiv(10**12<<max(0,-e),a<<max(0,e)))
    print("p upper bound (outward rounded, in parts per trillion)",bound)
    print("reject at 1e-6:",bound<=10**6)
if __name__=="__main__":
    ap=argparse.ArgumentParser(description=__doc__)
    ap.add_argument('--table')
    ap.add_argument('--counts')
    ap.add_argument('--denominator',type=int,default=10000)
    args=ap.parse_args()
    checks()
    power_bounds()
    if args.table:export_table(args.table,args.denominator)
    if args.counts:score(args.counts,args.denominator)

