"""Independent identities for the first variation, finite ray and central tests."""
from fractions import Fraction as F
import sympy as sp
if not __debug__: raise RuntimeError("Enable assertions")
def zero(g):
    assert sp.expand(g)==0
e,m,w,b,K,p,J,k0,D,u,price=sp.symbols('e m w b K p J k0 D u price')
loss,Vpr,arm,qn=sp.symbols('loss Vpr arm qn')
# loss = <I-K_X,V>, p=kappa, b=mean endpoint shift, Vpr=int b_i dq_i.
L=k0-p*b+J/(4*D)
B=loss-(k0-p*b)*m+Vpr-(1+w)*b
zero((1-e*m)*L+e*loss+(p-e*(1+w))*b+e*Vpr-(k0+(1-e*m)*J/(4*D)+e*B))
Dc=b-loss+(k0-p*b)*m-u-(1/p-m)*J/(4*D)-arm*qn/p
zero(k0-p*u-((1-p*m)*L+p*loss)-arm*qn-p*Dc)
C,h1,h2,P,Q,M=sp.symbols('C h1 h2 P Q M')
zero(P*Q-(2*M*(P+Q)-2*M**2-(P*P+Q*Q)/2+2*(M-(P+Q)/2)**2))
zero(2*M*P-P*P/2+h1*P-((2*M+h1)**2-(P-(2*M+h1))**2)/2)
print("PASS: normalized ray, bridge, mean-channel elimination")
v=sp.Matrix(sp.symbols('v0:4'))
w=sp.Matrix(sp.symbols('w0:4'))
def rot(v):
    u=sp.Matrix(v[1:])
    x,y,z=u
    return (v[0]**2-u.dot(u))*sp.eye(3)+2*u*u.T+2*v[0]*sp.Matrix([[0,-z,y],[z,0,-x],[-y,x,0]])
zero(sp.trace(rot(v).T*rot(w))-4*v.dot(w)**2+v.dot(v)*w.dot(w))
s=sp.Symbol("s")
zero(8*s*v.dot(w)-4*s*s+4*(v.dot(w)-s)**2-4*v.dot(w)**2)
print("PASS: relative quaternion pencil")
t=F("0.596")/F("2.4142")
assert 2*t/(1+t*t) < F(".465383")
kl=F(".66153")
assert (F("2.07261202678387644")+1/(2*kl))**2>8
assert 1-F("1.318")/(2*kl)>F(".0038")
assert F("1.318")<2*kl-F(".005")
print("PASS: replacement constants and required central mass")

a,b,d=sp.symbols('a b d')
zero((3-2*(a+b)+a*b)**2-(3-4*a+a*a)*(3-4*b+b*b)-(a-b)**2)
zero((d-p)*(-2*(a+b)+a*b)+d*a*b+2*(d-p)*(a+b)-(2*d-p)*a*b)
print("PASS: nonunitary bounds from the rotation pencil")
mass,arm,eta=sp.symbols('mass arm eta',positive=True)
test=eta*arm/(3*mass)
zero(test*eta*arm-sp.Rational(3,2)*mass*test**2-eta**2*arm**2/(6*mass))
print("PASS: single-center mass comparison")
