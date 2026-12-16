"""Small channel examples. Exact supports and numerical mutual information.
Rebuilds restricted input sets and uses a separate Blahut-Arimoto calculation.
"""
from math import comb, log2
from itertools import product
from orbit_audit import words, orbits, transitive, denom, lik, TRI, SPLIT

def capacity(rows):
    # The mutual information and the information-radius upper bound bracket C.
    p = [1/len(rows)]*len(rows)
    for _ in range(5000):
        q = [sum(x*y for x,y in zip(p,col)) for col in zip(*rows)]
        ds = [sum(w*log2(w/t) for w,t in zip(row,q) if w) for row in rows]
        lo = sum(w*d for w,d in zip(p,ds))
        hi = max(ds)
        if hi-lo<1e-12:
            return (hi+lo)/2
        v = [w*2**d for w,d in zip(p,ds)]
        p = [w/sum(v) for w in v]
    raise ArithmeticError('No convergence')

def Rstar(W,a,K):
    allowed=[]
    for C in orbits(len(W),a,K):
        rows=[[lik(W,u,y) for y in words(len(W[0]),a)] for u in C]
        if all(sum(v>0 for v in column)<=1 for column in zip(*rows)):
            allowed.extend([[v/(denom(W)**a) for v in row] for row in rows])
    return len(allowed),capacity(allowed)/a

def h(x):
    return -x*log2(x)-(1-x)*log2(1-x)
def rep(m,p):
    hy=0
    for i in range(m+1):
        v=(p**i*(1-p)**(m-i)+p**(m-i)*(1-p)**i)/2
        hy-=comb(m,i)*v*log2(v)
    return hy-m*h(p)

def demo():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    for W,name,target in [(TRI,'triangle',(log2(3)-.5)/2),(SPLIT,'split',1)]:
        m,c=Rstar(W,2,transitive(2)[0])
        assert abs(c-target)<2e-11
        print(f'{name} a=2: safe words {m}, R_star={c:.12f}')
    W=((9,1,0,0),(1,9,0,0),(0,0,9,1),(0,0,1,9))
    c,c2,c3=[rep(i,.1) for i in (1,2,3)]
    for K in sorted(transitive(3),key=len):
        m,rate=Rstar(W,3,K)
        mixed=3*c if len(K)==3 else c2+c
        target=log2(2*2**c3+6*2**mixed)/3
        assert m==(52 if len(K)==3 else 28) and abs(rate-target)<2e-11
        print(f'tagged BSC, |K|={len(K)}: safe words {m}, R_star={rate:.12f}')
    # A balanced orbit on two separated symbols of SPLIT has exact success one.
    for n in range(2,81):
        M=comb(n,n//2)
        assert M*(n+1)>=2**n
    print('PASS')
if __name__=='__main__':
    demo()
