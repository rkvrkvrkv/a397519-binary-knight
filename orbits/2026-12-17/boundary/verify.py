"""Finite tests of the one-row bound and the cycle calculation.
Python 3.10+ and NumPy. All probability comparisons here use exact arithmetic.
The asymptotic proofs, including all group reductions, are on paper.
"""
import itertools as it
import math
import collections
from fractions import Fraction as F
from functools import lru_cache
import numpy as np

def subgroups(b):
    ps = list(it.permutations(range(b)))
    idx = {p:i for i,p in enumerate(ps)}
    table = [[idx[tuple(p[i] for i in q)] for q in ps] for p in ps]
    def closure(gens):
        seen, todo = {0}, [0]
        while todo:
            row = table[todo.pop()]
            for g in gens:
                j = row[g]
                if j not in seen:
                    seen.add(j)
                    todo.append(j)
        return frozenset(seen)
    start = frozenset([0])
    seen, todo = {start}, [start]
    while todo:
        g = todo.pop()
        yield [ps[i] for i in g]
        for j in range(len(ps)):
            if j not in g:
                h = closure(g | {j})
                if h not in seen:
                    seen.add(h)
                    todo.append(h)

def perm(x, p):
    return sum(((x >> i) & 1) << j for i,j in enumerate(p))

def words(b, labels):
    # All orderings and independent choices. Each orbit is a tuple of integers.
    for order in set(it.permutations(labels)):
        for row in it.product(*order):
            yield sum(x << (b*i) for i,x in enumerate(row))

def dist_hist(b, labels):
    n = b*len(labels)
    distance = np.full(1 << n, n+1, dtype=np.int16)
    code = np.fromiter(words(b, labels), dtype=np.int64)
    distance[code] = 0
    assert (distance == 0).sum() == len(code)
    for i in range(n):
        view = distance.reshape(-1, 2, 1 << i)
        np.minimum(view, view[:,::-1,:]+1, out=view)
    return tuple(map(int, np.bincount(distance)))

@lru_cache(None)
def spectrum(b,p):
    return tuple(p**d * (1-p)**(b-d) for d in range(b+1)
                 for _ in range(math.comb(b,d)))

@lru_cache(None)
def sphere(b,p,volume):
    w = spectrum(b,p)
    k = int(volume)
    threshold = w[k] if k < len(w) else F(0)
    light = sum(max(t-threshold,0) for t in w)
    exact = sum(w[:k]) + (volume-k)*threshold
    assert exact == light + threshold*volume
    return light, threshold, exact

@lru_cache(None)
def compare(b,shape,hist,p):
    m = sum(c for c,l in shape)
    n = m*b
    size = math.factorial(m)
    for c,l in shape:
        size = size // math.factorial(c) * l**c
    assert size == hist[0]
    pc = sum(k*p**d*(1-p)**(n-d) for d,k in enumerate(hist))/size
    improved = False
    for u in (F(1,32),F(1,16),F(1,8),F(1,4),F(1,2),F(3,4),F(1)):
        coeff = [F(1)]
        exact_coeff = [F(1)]
        product = F(1)
        for c,l in shape:
            mass,threshold,top = sphere(b,p,F((1<<b)*c,m*l)/u)
            product *= top**c
            # Before replacing d! by c**d, convolve the exact class profile.
            terms = [math.comb(c,d)*math.factorial(d)*mass**(c-d)
                     *(threshold*F(1<<b,l))**d for d in range(c+1)]
            nxt = [F(0)]*(len(exact_coeff)+c)
            for i,a in enumerate(exact_coeff):
                for d,v in enumerate(terms):
                    nxt[i+d] += a*v
            exact_coeff = nxt
            for _ in range(c):
                nxt = [F(0)]*(len(coeff)+1)
                for j,a in enumerate(coeff):
                    nxt[j] += a*mass
                    nxt[j+1] += a*threshold*F((1<<b)*c,l)
                coeff = nxt
        genie = sum(a/math.factorial(j) for j,a in enumerate(exact_coeff))
        intermediate = sum(a/math.factorial(j) for j,a in enumerate(coeff))
        # Sum through m is a rational lower bound on exp(m*u).
        truncated = sum((m*u)**j/math.factorial(j) for j in range(m+1))
        assert pc <= genie <= intermediate <= truncated*product, (b,shape,hist,p,u)
        # A rational upper bound on exp(m*u) detects nonvacuous bounds.
        improved |= (1-u/32)**(-32*m)*product < 1
    return improved

def test_bound():
    count = nontrivial = repeated = flipped = nonvacuous = 0
    for b in range(1,5):
        groups = list(subgroups(b))
        assert len(groups)==[1,2,6,30][b-1]
        for G in groups:
            labs = sorted({tuple(sorted({perm(x,g) for g in G})) for x in range(1<<b)})
            for m in range(1,10//b+1):
                for labels in it.combinations_with_replacement(labs,m):
                    shape = tuple(sorted((c,len(o)) for o,c in collections.Counter(labels).items()))
                    hist = dist_hist(b, labels)
                    count += 1
                    nontrivial += hist[0]>1
                    repeated += any(c>1 for c,l in shape)
                    flipped += any(l>1 for c,l in shape)
                    for p in (F(1,20),F(1,10),F(1,4),F(2,5)):
                        nonvacuous += compare(b,shape,hist,p)
    print("Group and row-multiset instances",count)
    print("Instances with more than one word",nontrivial)
    print("With a repeated label",repeated)
    print("With a nonsingleton internal orbit",flipped)
    print("Exact success comparisons over four probabilities and seven u values",count*4*7)
    print("Instance and noise pairs with a certified bound below one",nonvacuous)

def test_cycles():
    # A perfect square odds ratio makes all truncated affinity calculations rational.
    # Square-root weights for p=1/10 are proportional to 3**(B-d).
    total=0
    for b in range(1,5):
        size = 1 << b
        for radius in range(b+1):
            vec = [3**(b-z.bit_count()) if z.bit_count()<=radius else 0 for z in range(size)]
            norm = sum(a*a for a in vec)
            mat = np.array([[vec[x^y] for y in range(size)] for x in range(size)],dtype=object)
            A = mat@mat.T
            s = sum(vec)**2
            assert np.all(A.sum(axis=1)==s)
            tr2 = int(np.trace(A@A))
            assert F(tr2,(size*norm)**2) <= F(1,2)**b * F(34,25)**b * F(10**b,norm)**2
            for cycle in range(2,7):
                Al = np.linalg.matrix_power(A,cycle)
                for permut in it.permutations(range(b)):
                    twisted = sum(Al[i,perm(i,permut)] for i in range(size))
                    assert twisted <= tr2*s**(cycle-2)
                    total += 1
    print("Twisted trace comparisons",total)

if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    test_bound()
    test_cycles()
    print('All checks passed')
