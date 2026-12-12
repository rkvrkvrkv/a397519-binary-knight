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

# Sanity check the product inequality on short chains.
def factors(x):
    groups = []
    for i in range(x.bit_length()):
        if x>>i&1:
            if not groups or i-groups[-1][-1] >= 3:
                groups.append([])
            groups[-1].append(i)
    a = b = 1
    prev = -1
    for g in groups:
        a *= f[g[-1]-g[0]+1]
        b *= f[g[0]-prev-2]
        prev = g[-1]
    b *= f[w+4-prev-2]
    return a,b

for w in range(1,11):
    t = [factors(i<<2) for i in range(1<<w)]
    for x,(a,b) in enumerate(t):
        for y,(c,d) in enumerate(t):
            if y&(x|(x>>1)):
                continue
            assert a<=d and c<=b
print("Fibonacci product check passed through width 10.")
