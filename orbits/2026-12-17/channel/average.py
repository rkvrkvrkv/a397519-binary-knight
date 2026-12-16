"""Check the 129-term average and the strict margins in Orbit-25-Bits.pdf."""
from fractions import Fraction as Q
from math import comb

def binary(w):
    t=comb(2*w,w)*9**w+2*sum(comb(2*w,j)*9**(2*w-j) for j in range(w+1,2*w+1))
    return Q(t,2*10**(2*w))

E=(2**36-1)*sum(comb(128,w)*binary(w) for w in range(129))/2**128
P=2*Q(9,10)**28-Q(80,81)*Q(9,10)**56
assert E<Q(1511,10**15)
assert Q(1019,10000)<(1-1024*E)*P<P<Q(102,1000)
upper=1024*E+2*binary(18)+binary(20)
assert upper<Q(3329,10**12)<Q(4,10**9)<Q(6851,10**12)<binary(16)
print("Exact rational checks passed. Rounded decimal values below.")
print("E",float(E),"upper",float(upper),"converse",float(binary(16)))
