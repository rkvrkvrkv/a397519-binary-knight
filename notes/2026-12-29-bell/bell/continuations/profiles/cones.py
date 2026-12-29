from itertools import product,combinations,combinations_with_replacement
from math import gcd
from functools import lru_cache
import sys,time
P=list(product(range(3),repeat=3))
def types(d):
    if d==7:
        yield (7,7,7)
        return
    for m in combinations_with_replacement(range(-2,3),3):
        if m>tuple(sorted([-x for x in m])):continue
        if sum(1 if abs(x)==1 else 2 for x in m)==d:yield m
def data(kind):
    d=7 if kind[0]==7 else sum(1 if abs(x)==1 else 2 for x in kind)
    def unit(i):return tuple(int(k==i) for k in range(d))
    u=iter([unit(i) for i in range(d)])
    zero=unit(-1)
    def col(k):
        x=next(u)
        if k==1:return (zero,zero,x)
        if k==-1:return (neg(x),zero,zero)
        y=next(u)
        if k==0:return (neg(x),zero,y)
        if k>0:return (zero,x,add(x,y))
        return (neg(add(x,y)),neg(x),zero)
    cols=[col(k) for k in kind]
    shift=neg(next(u)) if d==7 else zero
    pts=[tuple(c[z] for c,z in zip(cols,t)) for t in P]
    forms=[add(shift,*pt) for pt in pts]
    widths=add(*[add(c[-1],neg(c[0])) for c in cols])
    tests=[]
    for i,c in enumerate(cols):
        if any(c[-1]):tests.append(neg(forms[9*(2 if i==0 else 0)+3*(2 if i==1 else 0)+2*(i==2)]))
        if any(c[0]) or d==7:tests.append(forms[26-2*3**(2-i)])
    return d,pts,forms,widths,sorted(set(tests))
def neg(x):return tuple(-t for t in x)
def add(*a):return tuple(map(sum,zip(*a)))
def dot(a,b):return sum(i*j for i,j in zip(a,b))
def split(rr,form):
    plus=[];minus=[];zeros=[]
    for j,(r,z) in enumerate(rr):
        a=dot(form,r)
        if a>0:plus.append((r,z,a))
        elif a<0:minus.append((r,z,a))
        else:zeros.append((r,z))
    if not minus:return rr,[]
    if not plus:return [],rr
    shared=[(r,2*z+1) for r,z in zeros]
    for x,s,a in plus:
        for y,t,b in minus:
            m=s&t
            if any(u!=x and u!=y and (k&m)==m for u,k in rr):continue
            v=tuple(a*j-b*i for i,j in zip(x,y))
            g=gcd(*v);w=tuple(vv//g for vv in v)
            shared.append((w,2*m+1))
    return (shared+[(r,2*z) for r,z,h in plus],shared+[(r,2*z) for r,z,h in minus])
def cones(kind):
    d,pts,forms,widths,tests=data(kind)
    rr=[(tuple(int(j==i) for j in range(d)),(1<<d)-1-(1<<i)) for i in range(d)]
    for f in tests:
        rr,_=split(rr,f)
        if not rr:return
    def rec(rr,j):
        if j==len(check):
            yield [v for v,z in rr]
            return
        a,b=split(rr,check[j])
        if a:yield from rec(a,j+1)
        if b:yield from rec(b,j+1)
    check=sorted([f for f in set(forms) if min(f)<0<max(f)],key=lambda x:sum(map(abs,x)))
    yield from rec(rr,0)
if __name__=="__main__":
 for d in range(3,8):
    for k in types(d):
        t=time.time();s=list(cones(k))
        print(k,len(s),max(map(len,s),default=0),round(time.time()-t,3),flush=True)
