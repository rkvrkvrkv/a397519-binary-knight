"""Verify every numerical inequality for the four-stage cut bound.
Pure rational arithmetic. The atom-length inputs come from Strong/atoms4.cpp.
"""
from fractions import Fraction as Q
from random import Random
from itertools import product
from math import gcd

def insist(ok,*detail):
    if not ok:
        raise AssertionError(detail)

def thresholds():
    eta=Q(7,16)
    mu=[Q(x,10000) for x in (597,917,1137,1724)]
    cases=[ ((4,),1,17957), ((3,1),4,17932), ((2,2),3,10043),
            ((2,1,1),12,17938), ((1,1,1,1),36,17950)]
    insist(sum(mu)==eta)
    for j,M,N in cases:
        h=len(j)
        rho=sum(mu[:h-1],Q(0))
        v=mu[h-1]
        A=max(Q(max(j),2),v/(1-2*eta))
        insist(v+rho<=eta and 3*v<=1-rho and v>0)
        def score(b):
            total=Q(0)
            for i,z in enumerate(j):
                o=rho*int(i==b)
                L=(eta-o)/v if z==1 else Q(1)
                insist(L>=1)
                total+=z*(z+2*o)/L
            return total
        W=max(score(b) for b in range(h))
        def enough(n):
            rad=Q(9,4)*W
            y=n*v*v/M-A*A-rad
            return y>=0 and y*y>=4*A*A*rad
        insist(enough(N) and not enough(N-1),j,N)
        print('j=%s M=%s mu=%s rho=%s W=%s A=%s ceil=%d' % (j,M,v,rho,W,A,N))
    insist(max(z[-1] for z in cases)==17957)
    print("PASS threshold=17957")

def example(d):
    n = d*(d-1)**(d-2)
    unit = [[int(i == j) for j in range(d)] for i in range(d)]
    types = [[d*x for x in unit[0]]]
    for i in range(1, d-1):
        types.append([(d-1)*x+y for x, y in zip(unit[i], unit[i+1])])
    types.append([d*x for x in unit[-1]])
    proportions = [Q(1, d), Q(1, d-1)]
    for i in range(3, d):
        proportions.append((1-proportions[-1])/(d-1))
    proportions.append(1-sum(proportions))
    for j in range(1,d-1):
        insist(proportions[j].denominator == (d-1)**j, d, j)
    insist(gcd(proportions[0].denominator, proportions[-2].denominator)==1)
    y = [int(x*n) for x in proportions]
    insist(sum(y)==n and min(y)>0, d, y)
    for col in zip(*types):
        insist(sum(u*v for u,v in zip(col,y))==n, d, col)
    if d <= 4:
        # Count every submultiset, without the divisibility test.
        found = [z for z in product(*(range(v+1) for v in y))
                 if all(sum(u*v for u,v in zip(col,z))==sum(z)
                        for col in zip(*types))]
        insist(found==[(0,)*d, tuple(y)], d, found)
    return n, y


def trial(par, rows, b, symbols):
    # All variables integer after multiplying flows by the denominator.
    # A row (v,i,a) contributes sign[i] * a at vertex v.
    vcount=len(par)
    num, den=b.numerator,b.denominator
    e2=0
    cases=0
    for signs in product([-1,1],repeat=symbols):
        inp=[0]*vcount
        for v,i,a in rows:
            inp[v]+=signs[i]*a*den
        x=inp[:]
        r=0
        for v in reversed(range(vcount)):
            y=min(max(x[v],-num),num)
            r+=abs(x[v]-y)
            if v: x[par[v]]+=y
        e2+=y*y+2*num*r
        # Compare (4) simultaneously on every subset after clearing 4b.
        for X in range(1,2**vcount-1):
            f=[2*((X>>i)&1)-1 for i in range(vcount)]
            c=sum(f[v]!=f[par[v]] for v in range(1,vcount))
            lhs=2*num*sum(a*z for a,z in zip(f,inp))
            rhs=num*num*(4*c+1)+2*num*r+y*y
            insist(abs(lhs)<=rhs,par,rows,b,signs,X,lhs,rhs)
            cases+=1
    insist(e2<=len(rows)*den**2*2**symbols,par,rows,b,e2)
    return cases

def clipped():
    rnd=Random(13909)
    cases=0
    for j in range(150):
        vcount=rnd.randint(2,7)
        par=[-1]+[rnd.randrange(v) for v in range(1,vcount)]
        symbols=rnd.randint(1,6)
        rows=[]
        for i in range(symbols):
            rows.append((rnd.randrange(vcount),i,1))
            if rnd.randrange(3):rows.append((rnd.randrange(vcount),i,-1))
        b=Q(rnd.randint(1,10),rnd.randint(1,8))
        cases+=trial(par,rows,b,symbols)
    print('PASS 150 trees, inequalities',cases)
    # Duplicating the same sign with the same coefficient is disallowed.
    try:
        trial([-1,0,0],[(1,0,1),(2,0,1)],Q(3,1),1)
    except AssertionError:
        print('PASS invalid duplicate detected')
    else:
        raise AssertionError('inadmissible duplicate passed')

if __name__=='__main__':
    thresholds()
    clipped()
    for d in range(3,101):
        n,y=example(d)
        if d<=6: print('d=%d n=%d y=%s' % (d,n,y))
    print("PASS d=3..100, exhaustive indecomposability for d=3,4")
