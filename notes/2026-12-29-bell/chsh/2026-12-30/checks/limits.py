"""Exact tests of constraints which cannot simply be dropped."""
import json,sys
from fractions import Fraction as Q
from pathlib import Path
import sympy as m
assert __debug__
# L3 of lower17.tex; without the ceiling use D=h(x)-h(y) in [0,1].
p=dict(json.loads((Path(sys.argv[1])/'code/B/witness.json').read_text())['phi'])
a=lambda i:1-Q(p[i],10**6)
eps=Q(53,1000)
b=lambda i:(1+eps)*a(i)/(2*a(i)-1-eps)
rhs=800*(a(950000)+b(460000))+1+1/eps
assert (40-1)**2>rhs
print('L3 broken without ceiling, u=-20,v=20 left >=1521, right <=',rhs,float(rhs))
# Wrong consequence from reversing Stein equation in dimension three
T=m.Matrix([[0,0,0],[Q(4,5),0,0],[0,Q(6,5),0]])
X=m.diag(1,Q(9,25),Q(301,625));P=m.diag(1+Q(176,625),-Q(11,25),1)
assert X+T*X*T.T==m.eye(3) and P+T.T*P*T==m.eye(3) and P[1,1]<0
print('3x3 Stein counterexample: X and P',X.diagonal(),P.diagonal())
a=Q(292,1000);c=Q(1,3)-a
assert 4*(1+Q(1,3))*c*(1+c)<a
print('mass: opposite-max contradiction checked at 0.292')
# universal purity bound and sign of second derivative for convex mixtures (§6.2)
d,u=m.symbols('d u',positive=True)
assert m.simplify(4*((1-d/2)**2+(d/2)**2)-1-d**2-2*(1-d)-(1-d)**2)==0
assert m.simplify(m.diff(m.sqrt(2*u+u**2),u,2)+(2*u+u**2)**(-m.Rational(3,2)))==0
print('Choi purity and concavity check for square-root norm.')
# For scalar K=sqrt(s*a)I, at equality gamma=2c*t and z=c+t
# PSD requires g>=2a-a^2 and g<=2az-a^2.
# More precisely: (1-a)^2 >= 1-g, i.e. g >= 2a-a^2.
A,Z,G=m.symbols('A Z G')
assert m.expand((2*A*Z-A*A-G)+((1-A)**2-(1-G)))==2*A*Z-2*A
print('Scalar K: sum of determinants 2a(z-1). For 0<gamma<1/2, c=t=sqrt(gamma/2) blocks every a>0.')
# v9 width, exact numerical evidence: no dependence on printed decimal divisions
old=207266125466431-207261682935828;new=207266119708916-207263217770165
print('relative share of narrowing from lower side',float(Q(207263217770165-207261682935828,old-new)))
print('PASS')

