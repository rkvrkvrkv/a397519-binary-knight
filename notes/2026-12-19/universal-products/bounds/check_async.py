"""Integer certificate for the staggered-prefix estimate, base four.
No inputs, network or third-party packages. Run with Python 3.10+.
"""
from collections import Counter
from itertools import product
from fractions import Fraction as Q

if not __debug__:
    raise RuntimeError("Run without -O so all certificate checks are active.")

# Counts of possible x for each (z,g,f), where z=w-u-v+x, g=v-x, f=u-x.
X = Counter((w-u-v+x, v-x, u-x) for x,u,v,w in product(range(2),repeat=4))
FG = {(z,g) for z,g,f in X}
Z = {z for z,g in FG}
assert len(Z) == 5 and len(FG) == 9 and len(X) == 15
assert X[0,0,0] == 2 and max(X.values()) == 2
gamma = Q(200,41)


def certify(lam, mu, together):
    # All weights except the terminal value 1 are scaled by 1000.
    a1,a2,b0,b1,c = ((700,207,3500,1800,2000) if lam == mu == 2
                     else (696,205,3484,1869,1912))

    def A(z):
        return [1000,a1,a2][abs(z)]

    def B(z,g):
        if z==0:
            return 1000 if g else b0
        return b1 if abs(z)==1 else 1000

    def C(n):
        return c if n==2 else 1000

    # Final completions relative to the potential:
    # 6, 4 / B(0,0), and 2 / C(2), with the rescaling undone.
    for z in Z:
        assert sum(X[zz,g,f] for zz,g,f in X if zz==z)*1000 <= 6*A(z)
    for z,g in FG:
        assert sum(X[z,g,f] for f in [-1,0,1])*b0 <= 4*B(z,g)
    for n in (1,2):
        assert n*c <= 2*C(n)

    # At a step choose g and f from two unfinished columns (one when
    # their times coincide) and x from a column with 1 or 2 completions.
    # Any instance with one x value equal to 1 is covered by translating
    # the residue; it suffices to take x=0 when n=1.
    peak = Q(0)
    tested = 0
    for z1 in Z:
        for z2,g2 in ([(0,0)] if together else FG):
            for n in (1,2):
                spent = A(z1) * (1 if together else B(z2,g2)) * C(n)
                produced = [0]*4
                for z,g,f,x in product(Z, (-1,0,1), (-1,0,1), range(n)):
                    if (z1,g) not in FG:
                        continue
                    zz,gg=(z1,g) if together else (z2,g2)
                    if (zz,gg,f) not in X:
                        continue
                    r=(z - lam*g - mu*f + lam*mu*x) % 4
                    produced[r] += A(z) * (1 if together else B(z1,g)) * C(X[zz,gg,f])
                for s in produced:
                    assert gamma.denominator*s <= gamma.numerator*spent
                    peak=max(peak,Q(s,spent))
                    tested += 1
    return tested,peak


def main():
    checks = Counter()
    peaks = {}
    for lam,mu in product([1,2,3],repeat=2):
        for same in (False,True):
            n,peak=certify(lam,mu,same)
            key="same time" if same else "different times"
            peaks[key]=max(peaks.get(key,0),peak)
            checks[key]+=n
    for key in sorted(checks):
        print(f"{key}: {checks[key]} inequalities, peak {peaks[key]} <= {gamma}")

    # The symbolic inequalities use phi in an interval proved by
    # the sign of t^2-t-1. Here all comparisons use rational arithmetic.
    lo,hi=Q(16180339887498,10**13),Q(16180339887499,10**13)
    assert 1<lo<hi and lo*lo<lo+1 and hi*hi>hi+1
    assert gamma**2 > hi**6 and 16 > gamma*hi**2
    assert 16*gamma/lo**2 < Q(3101,1000)**3
    n_base=(gamma/(2*lo**2))**147 * 8**5
    s_base=(8/(lo*gamma))**147 * (4/gamma)**10
    assert n_base < Q(986,1000) and s_base < Q(998,1000)
    assert (2*hi)**147 * gamma**5 < Q(3158284,10**6)**157
    assert (2*lo)**147 * gamma**5 > Q(3158283,10**6)**157
    print("Combined factors in n and s are below 0.986 and 0.998.")
    print("Short numerator rate < 3.101; overall bound R in (3.158283, 3.158284).")


if __name__=="__main__":
    main()
