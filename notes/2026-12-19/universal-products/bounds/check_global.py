"""Finite integer certificate for the staggered prefix estimate in all bases.
Run python3 check_global.py with Python 3.10+ and no third-party packages.
"""
from collections import Counter
from fractions import Fraction
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O so the certificate checks are active.")

X = Counter((w-u-v+x, v-x, u-x) for x,u,v,w in product(range(2),repeat=4))
FG = {(z,g) for z,g,f in X}
Z = {z for z,g in FG}
assert len(Z) == 5 and len(FG) == 9 and len(X) == 15
assert X[0,0,0] == 2 and max(X.values()) == 2
S = 10000
ordinary = (6960,2050,34840,18690,19120)
zero_product = (7000,2070,35000,18000,20000)
ternary = (6694,1809,38273,19426,19804)


def verify(params, boundary=False):
    a1,a2,b0,b1,c = params
    gamma = Fraction(18503,3347) if params == ternary else Fraction(200,41)
    target = Fraction(47,10) if boundary else gamma
    count = Counter()
    peak = Counter()

    def A(z):
        return [S,a1,a2][abs(z)]

    def B(z,g):
        if z == 0:
            return S if g else b0
        return b1 if abs(z) == 1 else S

    def D(z,g,f):
        return c if X[z,g,f] == 2 else S

    def test(case,value,den):
        count[case] += 1
        assert value*target.denominator <= den*target.numerator
        peak[case] = max(peak[case],Fraction(value,den))

    # Startup, terminal costs and the removal of fixed low columns.
    assert 0 < 2*a2 <= a1 < S and a1+a2 <= S and S+a2 <= 2*a1
    assert 2*S <= b0 <= 4*S and S <= b1 <= b0
    assert S <= c <= 2*S and 9*S <= c*gamma and 3*S <= b0
    if boundary:
        assert params != ternary
        assert target*c >= Fraction(299,100)*3*S
    for z in Z:
        assert sum(X[zz,g,f] for zz,g,f in X if zz == z)*S <= 6*A(z)
    for z,g in FG:
        assert sum(X[z,g,f] for f in [-1,0,1])*b0 <= 4*B(z,g)

    # All local states, as weighted 3 by 3 grids indexed by g,f.
    grids = []
    for same in ([False] if boundary else [True,False]):
        for z1 in Z:
            for z2,g2 in ([(0,0)] if same else FG):
                den = A(z1)*(1 if same else B(z2,g2))
                cells = {}
                for g,f in product((-1,0,1),repeat=2):
                    zz,gg=(z1,g) if same else (z2,g2)
                    if (z1,g) in FG and (zz,gg,f) in X:
                        if boundary:
                            assert b0 % 4 == 0
                            out = b0//4 * sum(X[z1,g,u] for u in (-1,0,1))
                        else:
                            out = 1 if same else B(z1,g)
                        cells[g,f] = out * D(zz,gg,f)
                grids.append((den,cells))

    def direct(b,lam,mu):
        for den,cells in grids:
            for h in (1,2):
                spent = den*(S if h == 1 else c)
                produced = [0]*b
                for (g,f),v in cells.items():
                    for z,x in product(Z,range(h)):
                        r = (z - lam*g - mu*f + lam*mu*x) % b
                        produced[r] += A(z)*v
                for num in produced:
                    test(f'b={b}',num,spent)

    if params == ternary:
        for lam,mu in product([1,2],repeat=2):
            direct(3,lam,mu)
        return count,peak
    for lam,mu in product([1,2,3],repeat=2):
        if (lam*mu % 4 == 0) == (params == zero_product):
            direct(4,lam,mu)
    if params == ordinary:
        for b in range(5,11):
            for lam,mu in product([-1,1],repeat=2):
                direct(b,lam,mu)

    # b>=5. Each triple dominates possible entries of the kernel on
    # a line of three g or f values, with the other coordinate held still.
    def triples(kind,near):
        if kind == 'one':
            if near:
                return [(a1,S,a1),(S,a1,a2),(a2,a1,S)]
            return [(a2,S,a2),(a1,a1,a2),(a2,a1,a1),(S,a2,S)]
        if kind == 'two':
            p,q=S+a1,a1+a2
            return [(q,p,q),(p,q,p)]
        return [(2*a1,)*3]

    for kind in (['one'] if params == zero_product else ['one','two','far']):
        for near_g,near_f in product((False,True),repeat=2):
            if near_g and near_f:
                continue
            if (near_g or near_f) and (params == zero_product or kind != 'one'):
                continue
            for den,cells in grids:
                bounds = []
                for i,near in enumerate((near_g,near_f)):
                    bounds.append(sum(max(sum(v*tr[pair[i]+1]
                        for pair,v in cells.items() if pair[1-i] == d)
                        for tr in triples(kind,near)) for d in (-1,0,1)))
                test('slice '+kind, min(bounds), den*(S if kind=='one' else c))
    return count,peak


if __name__ == '__main__':
    for name,p in [('b=3',ternary),('ordinary',ordinary),('zero product',zero_product)]:
        cnt,maxima = verify(p)
        print(name,sum(cnt.values()),'inequalities, peak',max(maxima.values()))
        if p != ternary:
            cnt,maxima = verify(p, True)
            print(name,'terminal',sum(cnt.values()),'inequalities, peak',max(maxima.values()))


    lo,hi = Fraction(16180339887498,10**13),Fraction(16180339887499,10**13)
    assert 1 < lo < hi and lo*lo < lo+1 and hi*hi > hi+1
    gamma3,gamma4 = Fraction(18503,3347),Fraction(200,41)
    assert gamma3 > 2*hi**2 and gamma3*lo > 8
    assert 2*gamma3 < Fraction(3325127,10**6)**2
    assert 128 > gamma4**2 * hi**3 and 64*gamma4 > hi**11
    assert 512*gamma4/lo**2 < Fraction(3138,1000)**6
    print('Ternary bound < 3.325127. Mixed short numerator rate < 3.138.')

    assert Fraction(4,3)**4 * Fraction(2,3)**3 < 1
    assert Fraction(3134,1000)**4 * 32 < Fraction(31526,10000)**7
    assert Fraction(4,3)**20 * Fraction(200,299)**727 < Fraction(8,9)**747
    print('The two mixed boundary comparisons and divisor savings hold.')
