"""Symbolic verification of the short proof, including a deliberately broken sign."""
import sympy as m
from itertools import product
assert __debug__
x,y,w,c,t,v,a=m.symbols('x y w c t v a',real=True)
s=1+m.sqrt(2);Z=m.diag(1,-1);X=m.Matrix([[0,1],[1,0]]);Y=m.I*X*Z
k=m.kronecker_product
H=c*k(Z,Z)+v*k(Z,X)+t*k(X,X)
V=m.Matrix([1,0,0,1]);K=k(m.Matrix([[x,w],[0,y]]),m.eye(2))
U=m.Matrix([0,x,-y,w])
N=K.T*(V*V.T-m.eye(4))*K
assert N==-x*y*k(Y,Y)-U*U.T and N[1,3]==N[3,1]==-x*w
assert (H*H+(2*c*t)*k(Y,Y)-(c*c+t*t+v*v)*m.eye(4)).expand()==m.zeros(4)
Q=m.eye(4)-H-c*t*k(Y,Y)
L=Q[1:,1:]-Q[1:,0]*Q[0,1:]/(1-c)
L=L.applyfunc(lambda z:m.factor(m.expand(z).subs(v*v,1-c*c-t*t)))
assert (L[:2,:2]-m.Matrix([[t*t/(1-c),-(1+c)*t],[-(1+c)*t,1+c]])).applyfunc(m.simplify)==m.zeros(2)
assert (L[:2,2]-L[:2,1]*v/(1+c)).applyfunc(m.simplify)==m.zeros(2,1)
d=c*(1+2*c)
assert m.simplify((1/(1-c)-d)*(1+c-c*c/d)-1-c*c*(1-2*c+2*c*c+4*c**3)/((1-c)*(1+2*c)))==0
P=(1+2*c)*(1+c)**2
J=m.cancel(((1+(2-s)*c)*P-1)/c)
f=m.expand(P-2*s*c*(1+c)-s*J/16)
assert m.simplify(P*((1-s*d*t*t)*(1-s*c*c/d)-(1-c*c-t*t)*s*c*c/(d*(1+c)**2))-f-s*J*(m.Rational(1,16)-c*c*t*t))==0
assert all(z>0 for z in m.Poly(f-m.Rational(9,20)+m.Rational(27,20)*c-2*c**3,c).all_coeffs())
assert sum(min(0,z) for z in m.Poly(J,c).all_coeffs())+J.subs(c,0)>2
# Scalar gain on the two Bell sectors
W=m.Matrix.hstack(V,m.Matrix([0,1,-1,0]),m.Matrix([1,0,0,-1]),m.Matrix([0,1,1,0]))
D=(W.T*(m.eye(4)-H+a*(V*V.T-m.eye(4)))*W/2).expand()
assert D[:2,2:]==m.zeros(2,2)
assert m.simplify(m.expand(D[:2,:2].det()).subs(v*v,1-c*c-t*t)-2*a*(c+t)+a*a+2*c*t)==0
assert m.expand(D[2:,2:].det()).subs(v*v,1-c*c-t*t).expand()==(1-a)**2-(1-2*c*t) or m.simplify(D[2:,2:].det().subs(v*v,1-c*c-t*t)-(1-a)**2+1-2*c*t)==0
for g in [m.Rational(1,2),1]:
 assert m.simplify(2/s*m.sqrt(2*g)-1/s**2-g)>=0
print('PASS: rank-one identity, Schur complement, contraction polynomial, scalar-filter sectors.')
def minors(A):
 return [m.simplify(A[:i,:i].det()) for i in range(1,5)]
R=m.Rational
p,q=R(18,100),R(57,100)
C=lambda z:(1-z*z)/(1+z*z)
S=lambda z:2*z/(1+z*z)
cv,tv,vv=C(p),S(p)*S(q),S(p)*C(q)
assert R(1,2)<=2*cv*tv<=R(33,50)
vals={x:R(87,100),y:R(94,100),w:-R(9,100),c:cv,t:tv,v:vv}
assert all(z>0 for z in minors((m.eye(4)-K.T*K).subs(vals)))
good=(s*(m.eye(4)-H)+N).subs(vals);wrong=m.Matrix(good)
wrong[1,3]=wrong[3,1]=-good[1,3]
assert all(z>0 for z in minors(wrong)) and minors(good)[-1]<0
print('Wrong-sign false positive p,q:',p,q,'wrong minors',minors(wrong),'true det',minors(good)[-1])
print('Decimal diagnostics:',[float(z) for z in minors(wrong)],float(minors(good)[-1]))
