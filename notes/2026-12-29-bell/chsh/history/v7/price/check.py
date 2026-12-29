"""Exact upper endpoint in the single application of the normal equations."""
from fractions import Fraction as F

p, m1, m2, r1, r2, z1, z2, n = [
    F(v, 10**12) for v in (619585359250, 62386135069, 31751218245,
                            129987597051, 105113780268,
                            82911130573, 214231363371, 72015885741)]
q = 1 - p - m1*(1 + r1 + n) - m2*(1 + r2)
R = F(707106781186548, 10**15)
assert R**2 > F(1,2) and R < 1 and q > 0
B = q + R*sum(m*(1 - z*z + 2*z)/(1 + z*z)
              for m,z in ((m1,z1),(m2,z2)))
assert B/(2*(1 - R)*p) < F(966518, 10**6)
print("The v6 probe on an unrestricted contact requires x < 0.966518 if rigid.")

