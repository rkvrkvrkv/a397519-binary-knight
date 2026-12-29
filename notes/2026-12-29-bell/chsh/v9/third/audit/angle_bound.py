"""One-sided enclosure of the strengthened centre residual, with rational square roots."""
from fractions import Fraction as Q
from math import isqrt
if not __debug__: raise RuntimeError('Assertions required')
def up(x):
 n=10**14
 return Q(1+isqrt(x.numerator*n*n//x.denominator),n)
t=up(Q(8));d=Q('.29065');u=Q('1.531'); lower=Q('2.072612');m=Q('2.4142')
best=Q(5)
for j in range(120):
 a=Q(j,120);b=Q(j+1,120)
 z=2*m*a/(m*m+a*a)
 F=u*(1-up(1-Q('.978')*z*z/u))
 for i in range(20):
  r=Q('.00647')*i/20
  s=Q('.00647')*(i+1)/20
  e=Q('.00384')-Q('.595')*r
  V=(up(e)+up(e+d-F))**2
  P=(up(V)+up(Q('.00384')))**2
  H=Q('3.036')+6*s+P+up((8*P+18*V)*s)
  gap=(lower-H/4)/t-Q('.405')-Q('.042')*b*b
  best=min(best,gap)
  assert gap>0
print("PASS, gap at least",float(best))
