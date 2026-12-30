"""Independent dyadic enclosure via angular derivatives. No imports from K7I."""
from math import isqrt
from fractions import Fraction as Q
assert __debug__
S=1<<240
class B:
 def __init__(s,x,b=None):
  if b is not None:s.l,s.h=x,b
  elif type(x)==B:s.l,s.h=x.l,x.h
  else:
   x=Q(x)*S;s.l=x//1;s.h=-((-x)//1)
  assert s.l<=s.h
 def __neg__(s):return B(-s.h,-s.l)
 def __add__(s,x):
  x=B(x);return B(s.l+x.l,s.h+x.h)
 __radd__=__add__
 def __sub__(s,x):return s+-B(x)
 def __rsub__(s,x):return -s+x
 def __mul__(s,x):
  x=B(x);v=[a*b for a in (s.l,s.h) for b in (x.l,x.h)]
  return B(min(v)//S,-((-max(v))//S))
 __rmul__=__mul__
 def inv(s):
  assert s.l>0
  return B(S*S//s.h,-((-S*S)//s.l))
 def __truediv__(s,x):return s*B(x).inv()
 def __rtruediv__(s,x):return x*s.inv()
 def __gt__(s,x):return s.l>B(x).h
 def __lt__(s,x):return s.h<B(x).l
 def __repr__(s):return str((s.l/S,s.h/S))
def sq(x):
 x=B(x);assert x.l>0
 return B(isqrt(x.l*S),isqrt(x.h*S)+1)
def interval(a,b):return B(B(a).l,B(b).h)
