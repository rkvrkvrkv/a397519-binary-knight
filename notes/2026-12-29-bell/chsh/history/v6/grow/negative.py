"""An exact counterexample to extrapolating the old formulas to the new endpoint.
Q[sqrt(2)] evaluation of the unaveraged sector and two deliberate omissions."""
from sympy import Rational as f, sqrt, Matrix, factor, simplify, N
if not __debug__:raise ValueError("assertions required")
Q=sqrt(2);c=1-1/Q
rho=f(391,5000)
t=4*rho/(1+rho)**2
k8=(2+c*(1-t))/(Q-1)
def case(new):
 x=f(3,25)
 l=(Q-1)*x
 co=(1-l*l)/(1+l*l);si=2*l/(1+l*l)
 u2=rho*(1-x*x)**2*(1-(f('.626') if new else f('.75'))*x*x)**2
 D=(1+f('1.027')*x+f('.175')*x*x+f('2.421')*x**3-f('2.856')*x**4) if new else (1+f('1.02')*x+f('.16')*x*x+2*x**3-x**4)
 w=(1-x)/D
 s=(1-u2)/(1+u2);d=(1-w*w)/(1+w*w)
 j=(1-s*s)*(1-d*d)
 # other side is the center, e=1
 h=Q*k8-3+s*d
 z=(s+d-k8*(co+si))/Q
 a=simplify(h*h-2*z*z)
 det=simplify(a-j)
 print('new',new,'full determinant',N(det,14),'omitting the third square',N(a,14))
 assert a>0
 assert det>f('.008') if new else det<f('-.005')
case(False);case(True)
print('PASS: rejected false extrapolation')
