"""Rigorous rational enclosures for the BSC(1/10) two-position example.
All comparisons use integers or fractions. No optimizer or logarithm library.
"""
from fractions import Fraction as F
from math import factorial
from functools import lru_cache

N = 42
U = 1 << 128
def down(x):
    return F((x*U)//1,U)
def up(x):
    return -down(-x)

def unit_ln(x):
    assert 1 <= x <= 2
    z = (x-1)/(x+1)
    v = 2*sum(z**i/i for i in range(1,2*N,2))
    tail = 2*z**(2*N+1)/((2*N+1)*(1-z*z))
    return down(v), up(v+tail)

LN2 = unit_ln(F(2))
def reduce_two(x):
    x=F(x)
    assert x>0
    k=0
    while x<1:
        x*=2
        k-=1
    while x>=2:
        x/=2
        k+=1
    return k,unit_ln(x)

@lru_cache(None)
def log2_bounds(x):
    k,(lo,hi) = reduce_two(x)
    return k+down(lo/LN2[1]), k+up(hi/LN2[0])

def power_upper(x,t):
    # Upper bound x**t for positive t and the small exponents in this witness.
    k,(_,hi) = reduce_two(x)
    arg = up(t*(hi+k*LN2[int(k>=0)]))
    assert t>0 and abs(arg)<=1
    # Taylor remainder <= e/(N+1)! on [-1,1].
    return up(sum(arg**i/factorial(i) for i in range(N+1))+F(3,factorial(N+1)))

def capacity_example():
    def h(x):
        return tuple(-x*log2_bounds(x)[1-i]-(1-x)*log2_bounds(1-x)[1-i]
                     for i in (0,1))
    a,b=h(F(1,10))
    c,d=h(F(18,100))
    assert F('0.37104292927485') < (1+c-2*b)/2
    assert (1+d-2*a)/2 < F('0.37104292927487')
    print('0.37104292927485 < R_star < 0.37104292927487')

def prove():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    capacity_example()
    # Row order 00, 11, {01,10}. Columns 00, 01, 10, 11.
    T = [[F(v,200) for v in row] for row in
         [[162,18,18,2],[2,18,18,162],[9,81,81,9]]]
    ell = [0,0,1]
    assert list(map(sum,T)) == [1,1,F(9,10)]
    r = F(9,10) # aR, with a=2 and R=.45
    s = F('0.081735709048746')
    u = F('0.215268565983831')
    Q = [(1-u)/2,u/2,u/2,(1-u)/2]
    assert 0<s<1 and min(Q)>0 and sum(Q)==1
    dual_terms=[]
    for row,l in zip(T,ell):
        z_hi = sum(w*power_upper(w/q,s/(1-s)) for w,q in zip(row,Q))
        dual_terms.append(s*l+(1-s)*log2_bounds(z_hi)[1])
    lower = (s*r-max(dual_terms))/2
    # Feasible joint law for the upper bound. Last entries are exact complements.
    t = F('0.061244949880852')
    P = [(1-t)/2,(1-t)/2,t]
    x,b,c = map(F,['0.824134157720479','0.084492539979178','0.037651929764716'])
    v0 = [x,b,b,1-x-2*b]
    V = [v0,v0[::-1],[c,F(1,2)-c,F(1,2)-c,c]]
    assert min(P)>0 and sum(P)==1 and all(min(row)>0 and sum(row)==1 for row in V)
    pz = [sum(w*y for w,y in zip(P,col)) for col in zip(*V)]
    L = sum(w*l for w,l in zip(P,ell))
    h_lo = -sum(w*log2_bounds(w)[1] for w in P)
    assert L<=r<=h_lo+L
    D_hi = sum(w*y*log2_bounds(y/g)[1] for w,row,target in zip(P,V,T)
               for y,g in zip(row,target))
    I_lo = sum(w*y*log2_bounds(y/g)[0] for w,row in zip(P,V)
               for y,g in zip(row,pz))
    upper = (D_hi+max(0,r-L-I_lo))/2
    assert F('0.00550331549383') < lower <= upper < F('0.00550331549385')
    print('0.00550331549383 < E(0.45) < 0.00550331549385')
    assert -10000*lower < log2_bounds(F('2.72e-17'))[0]
    print('n=10000, rate at least 0.45: Pc < 2.72e-17')
    print('PASS (rational interval arithmetic)')
if __name__ == '__main__':
    prove()
