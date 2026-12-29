"""Rational check of the support constants. Standard library only."""
from fractions import Fraction as F
if not __debug__: raise RuntimeError("Enable assertions")
z=F("2.07260857264240")
q=F("1.414214")
t=F("1.73205")
assert q*q>2 and 0<t*t<3
m=(z-2)/(4*(q-1))
assert m>F(".04382")
assert m-(2-t)**2/2>F(".00792")
print("Forest and girth-six support bounds verified.")
u=F(1,266);v=F(1,64)
assert (1+v)**2*u*(2+u)<F(".51")**2*v*(2+v)
t=v+u*(1-v)-F(1,256)
assert t>0 and t*t>u*(2+u)*v*(2+v)
print("One-sided amplification constants verified.")
