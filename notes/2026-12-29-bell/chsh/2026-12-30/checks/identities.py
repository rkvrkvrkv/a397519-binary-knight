"""Differentiate angular slack from the original arccos formulas with SymPy."""
from sympy import symbols, sqrt, diff, cancel, factor, simplify
r,y=symbols('r y',positive=True)
t=1-r;u=y-2;v=t*(1+r);w=1+v;b=2*t+u;c=u*(4+u);d=b*b+c
n=c-r*(2*t*t+u*(1+r*r))
A=(2-r*y)/b;O=(4-y-2*r)/b;T=A/sqrt(w);X=1-r-r*r;Y=(1+r)*sqrt(1-r*r)
assert cancel(X*X+Y*Y-w)==0
for co,den,dr,dy in [(A,v*c/b**2,c/b**2,2*v/b**2),(O,8*t*u/b**2,4*u/b**2,4*t/b**2),(T,v*d/(w*b*b),2*n/(w*b*b*sqrt(w)),2*v/(b*b*sqrt(w)))]:
 assert cancel(1-co*co-den)==0
 assert simplify(diff(co,r)+dr)==0 and simplify(diff(co,y)+dy)==0
assert simplify((X*diff(Y,r)-Y*diff(X,r))*sqrt(1-r*r)-(2-r)*(1+r))==0
print('PASS: sine squares, both partial derivatives of the three cosines, and chi derivative.')
