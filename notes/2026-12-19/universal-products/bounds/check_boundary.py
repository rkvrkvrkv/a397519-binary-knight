"""Independent exact check of the boundary estimates. Python 3.10+."""
from collections import Counter
from fractions import Fraction as Q
from itertools import product

if not __debug__:
    raise RuntimeError("Run without -O so all certificate checks are active.")

g = Q(200, 41)
end = Q(47, 10)
kappa = end / g
solutions = Counter((x + w - u - v, v - x, u - x)
                    for x, u, v, w in product(range(2), repeat=4))
completions = Counter()
for (z, g0, f), count in solutions.items():
    completions[z, g0] += count
zs = {z for z, g0 in completions}
assert len(zs) == 5 and len(completions) == 9
assert sum(solutions.values()) == 16


def verify(lam, mu):
    a1, a2, b0, b1, c = ((700, 207, 3500, 1800, 2000) if lam == mu == 2
                          else (696, 205, 3484, 1869, 1912))

    def A(z):
        return [1000, a1, a2][abs(z)]

    def B(z, g0):
        if (z, g0) == (0, 0):
            return b0
        return b1 if abs(z) == 1 else 1000

    def D(h):
        return c if h == 2 else 1000

    def terminal(z, g0):
        assert b0 % 4 == 0
        value = (b0 // 4) * completions[z, g0]
        assert value <= B(z, g0)
        return value

    for z1, (z2, g2), h in product(zs, completions, (1, 2)):
        current = A(z1) * B(z2, g2) * D(h)
        following = Counter()
        for (u, g0), (v, g1, f) in product(completions, solutions):
            if u != z1 or (v, g1) != (z2, g2):
                continue
            weight = terminal(u, g0) * D(solutions[v, g1, f])
            for x, z in product(range(h), zs):
                r = (z - lam * g0 - mu * f + lam * mu * x) % 4
                following[r] += A(z) * weight
        for r in range(4):
            ratio = Q(following[r], current)
            assert ratio <= end
            yield ratio


def main():
    ratios = [x for a, b in product((1, 2, 3), repeat=2) for x in verify(a, b)]
    assert len(ratios) == 3240 and max(ratios) == Q(4696432, 1000000)
    print(f"{len(ratios)} terminal inequalities. Peak {max(ratios)} <= {end}.")
    lo, hi = Q(16180339887498, 10**13), Q(16180339887499, 10**13)
    assert 1 < lo < hi and lo*lo < lo + 1 and hi*hi > hi + 1
    assert 0 < 3/g < kappa < 1 and 4/g < kappa
    assert (8/(lo*g))**8 * kappa**3 < 1
    assert (g/4)**30 * (64/g)**11 < Q(3134, 1000)**30
    assert (g/(2*lo**2))**727 * (64/g)**20 < 1
    assert (2*lo)**727 * (g/4)**20 > Q(3152608, 10**6)**747
    assert (2*hi)**727 * (g/4)**20 < Q(3152609, 10**6)**747
    print("All comparisons hold. R is strictly between 3.152608 and 3.152609.")


if __name__ == "__main__":
    main()
