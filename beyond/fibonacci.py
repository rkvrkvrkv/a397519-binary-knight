"""Rigorous Fibonacci boundary for the two-row lemma, standard library only."""
from fractions import Fraction as Q
from math import isqrt
f = [0,1]
for n in range(2,121):
    f.append(f[-1]+f[-2])
lo, hi = Q(1914605,1000000), Q(1914606,1000000)
D = 10**12
def bounds(q):
    z = 1/q
    low = sum(Q(isqrt(D*D*f[n]),D)*z**n for n in range(1,121))
    # sqrt(F_n) <= (3/2)^n since F_n <= 2^n
    r = z*Q(3,2)
    high = low + z/(1-z)/D + r**121/(1-r)
    return z*low**2,z*high**2
assert bounds(lo)[0] > 1
assert bounds(hi)[1] < 1
assert hi**10000 < 2**9371
print("1.914605 < q < 1.914606 < 2^(9371/10000)")
print("Certified zG(z)^2 upper bound at z=1/1.914606:",float(bounds(hi)[1]))

