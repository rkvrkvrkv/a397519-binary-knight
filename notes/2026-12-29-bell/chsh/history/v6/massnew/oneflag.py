"""Endpoint enclosure and numerical parametrization of the one-flag curve.

The endpoint enclosure uses fractions. Interior rows are illustrative
floating-point checks only. No third-party dependencies.
"""
from fractions import Fraction as F
from math import acos, atan2, cos, pi, sin, sqrt


def enclose_root():
    # Compare cos(delta-2 phi) to cos(d) without inverse trig.
    # For phi in (0, pi/8), the polynomial sign below equals
    # sign(2 phi + d - delta).
    L = F(141421356237309504880168872420969807856967187537694, 10**50)
    U = L + F(1, 10**50)
    assert L**2 < 2 < U**2

    def sign(k):
        x = [3*r - 4*k - 1/(2*k) for r in (L, U)]
        y = [3 - 4*k*(2*r - 2) for r in (U, L)]
        assert F(95,100) < x[0] <= x[1] < 1
        assert F(95,100) < y[0] <= y[1] < 1
        # sqrt(2) y - (2x²-1) > 0, isolate 2x sqrt(1-x²).
        a = L*y[0] - (2*x[1]**2 - 1)
        b = U*y[1] - (2*x[0]**2 - 1)
        assert 0 < a <= b
        if 4*x[1]**2*(1-x[0]**2) < a*a:
            return -1
        assert 4*x[0]**2*(1-x[1]**2) > b*b
        return 1

    lo, hi = F("0.61544302780518350830213341612931640"), F("0.61544302780518350830213341612931641")
    assert sign(lo) == -1 and sign(hi) == 1
    return lo, hi


t = sqrt(8)
delta = pi / 4


def zero(func, lo, hi):
    for _ in range(52):
        mid = (lo + hi) / 2
        if func(mid) < 0:
            lo = mid
        else:
            hi = mid
    return (lo + hi) / 2


def interior(s):
    def pair(theta):
        def residual(phi):
            return (sqrt(1+64*s*s-16*s*cos(phi))
                    + cos(delta-theta-2*phi) - 8*s)
        phi = zero(residual, 0., (delta-theta)/2)
        d = delta-theta-2*phi
        return phi, d, 8*s-cos(d)
    def match(theta):
        return 2*sqrt(1+4*t*t*s*s-4*t*s*cos(theta))-1-pair(theta)[2]
    theta = zero(match, 0., delta)
    phi, d, L = pair(theta)
    eta = atan2(sin(phi), 8*s-cos(phi))
    gamma = atan2(sin(theta), 2*t*s-cos(theta))
    p, q, b = 1/sin(d), 1/sin(phi+eta), 1/(2*sin(theta+gamma))
    norm = p + 2*q + b
    p, q, b = (v/norm for v in (p, q, b))
    score = 2*p + 4*q*cos(eta) + b*t*cos(gamma)
    overlap = (p*(1+cos(d))+2*q*(1+cos(phi+eta))+2*b*(1+cos(theta+gamma)))/4
    assert delta + gamma + 2*eta < pi/2
    assert abs(overlap - s*score - (1-L)/4) < 1e-12
    return score, overlap


if __name__ == "__main__":
    lo, hi = enclose_root()
    print("Exact terminal slope enclosure", lo, hi)
    print("Slope, score, overlap (floating-point cross-check)")
    previous = 2
    for i in range(1, 100):
        s = .25 + (float(lo)-.25)*i/100
        score, overlap = interior(s)
        assert previous < score < t
        previous = score
        if i % 10 == 0:
            print(f"{s:.10f} {score:.10f} {overlap:.10f}")
