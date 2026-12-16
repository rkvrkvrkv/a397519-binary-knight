"""Independent finite tests for Orbit-Transfer. Python 3.10+, no third-party imports.

All comparisons that decide PASS use integers. The tests concern finite
identities in the proof, not the CLT or the asymptotic coding theorems.
"""
from itertools import permutations
from math import lcm, comb
from fractions import Fraction


def ml_membership():
    # XOR the true word to 0. For every code containing it, compute the
    # probability of winning (averaged over uniform tie priorities) at each mask.
    n = 4
    L = 1 << n
    scale = lcm(*range(1,L+1))
    other = []
    for z in range(L):
        less = equal = 0
        for x in range(1,L):
            a, b = (z^x).bit_count(), z.bit_count()
            if a < b:
                less |= 1 << (x-1)
            if a == b:
                equal |= 1 << (x-1)
        other.append((less,equal))
    comparisons = inequalities = strict = 0
    for code in range(1 << (L-1)):
        f = [0 if code & a else scale // (1+(code&b).bit_count())
             for a,b in other]
        for z in range(L):
            for i in range(n):
                if z & (1<<i):
                    assert f[z^(1<<i)] >= f[z]
                    comparisons += 1
        for q in (10,3):
            mass, win = [0]*5, [0]*5
            for z in range(L):
                k = z.bit_count()
                a = (q-1)**(4-k)
                mass[k] += a
                win[k] += a*f[z]
            assert sum(mass) == q**4
            for k in range(4):
                gap = sum(win[:k+1])*q**4 - sum(win)*sum(mass[:k+1])
                assert gap >= 0
                inequalities += 1
                strict += gap > 0
    print('All 32768 codes containing 0, length four')
    print('One-bit corrections', comparisons, 'association inequalities',
          inequalities, 'strict', strict)


def direct():
    # Complete cyclic orbits at length two and three, product with their
    # complements, then all ordered relative coordinate permutations.
    total = duplicates = partial = 0
    for n in (2,3):
        mask = (1<<n)-1
        for x in range(1<<n):
            orbit = sorted({((x<<k)|(x>>(n-k)))&mask for k in range(n)})
            for N in (2*n, 2*n+1):
                D = set(u|((v^mask)<<n) for u in orbit for v in orbit)
                assert len(D) == len(orbit)**2
                assert all(w.bit_count()==n for w in D)
                def success(U,b):
                    return Fraction(sum(9**(b-min((w^y).bit_count() for w in U))
                                        for y in range(1<<b)), len(U)*10**b)
                s = success(orbit,n)
                assert success(D,N)==s*s
                # A permuted copy of D. Count multiplicities under all N! permutations.
                images = {}
                for perm in permutations(range(N)):
                    D2 = frozenset(sum(((w>>i)&1)<<j for i,j in enumerate(perm)) for w in D)
                    images[D2]=images.get(D2,0)+1
                count = sum(images.values())
                mult = {y:0 for y in range(1<<N)}
                ov = 0
                for D2, multiplicity in images.items():
                    total += multiplicity
                    for y in D2:
                        mult[y] += multiplicity
                    U = D|D2
                    overlap = len(D&D2)
                    ov += overlap*multiplicity
                    duplicates += multiplicity*(overlap>0)
                    partial += multiplicity*(0<overlap<len(D))
                    distinct = success(U,N)
                    indexed = distinct*Fraction(len(U),2*len(D))
                    assert indexed <= s*s and indexed <= distinct
                    assert distinct >= s*s*Fraction(len(D),len(U))
                assert ov*comb(N,n)==count*len(D)**2
                for y,a in mult.items():
                    assert a*comb(N,n) == (count*len(D) if y.bit_count()==n else 0)
    print('Relative permutations with multiplicity',total,'overlapping',duplicates,
          'partially overlapping',partial)


def cutoff():
    # Finite, independent checks at the hardest target R=C for p=1/10.
    # I-NC=(N/10-k)log2(9). Use the worst K<3*2^(NC).
    assert 2**10*9**9 < 2**6*10**10  # C < .6
    assert 24*2049 < 9**5 and 9*2048 > 135**2
    assert Fraction(1,2)-Fraction(241,1350) > Fraction(32,100)
    assert 6*2049*1000 < 2**(2*2048//5)
    assert Fraction(7,8)*Fraction(32,100)-Fraction(1,1000)>Fraction(1,4)
    for N in (2048,4096,8193,16384):
        k = N//10
        while 9**(N-10*k)<(24*(N+1))**10:
            k -= 1
        term = num = 9**N
        for j in range(1,k+1):
            term, r = divmod(term*(N-j+1),9*j)
            assert not r
            num += term
        prob = Fraction(num,10**N)
        bad = Fraction(6*(N+1),2**(2*N//5))
        lower = Fraction(7,8)*prob-bad
        # The large-N estimate 2/5 from the CLT need not hold here.
        # Section 6 proves 0.32 and the desired 1/4 uniformly from 2048.
        assert prob>Fraction(32,100) and lower>Fraction(1,4)
        assert (prob>=Fraction(2,5)) == (N in (8193,16384))
        print('N',N,'last accepted count',k,'lower bound (floor, ppm)',int(lower*10**6))


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required')
    ml_membership()
    direct()
    cutoff()
