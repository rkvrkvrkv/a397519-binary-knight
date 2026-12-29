"""Finite algebra in the v8 central-channel section. Python 3 + SymPy."""
import sympy as s
if not __debug__:
    raise RuntimeError("require assertions")

I=s.I
x,y,z=s.symbols('x y z',real=True)
w=s.Matrix([x,y,z])
sigma=[s.Matrix([[0,1],[1,0]]),s.Matrix([[0,-I],[I,0]]),s.diag(1,-1)]
ket=s.Matrix([1,0,0,1])/s.sqrt(2)
def O(A): return s.kronecker_product(s.eye(2),A)
E=s.Matrix.hstack(ket,*[O(-I*a)*ket for a in sigma])
assert s.simplify(E.H*E)==s.eye(4)
def cross(v):
    u,v,w=v
    return s.Matrix([[0,-w,v],[w,0,-u],[-v,u,0]])
Sw=s.zeros(4); Sw[1:,0]=w; Sw[0,1:]=-w.T; Sw[1:,1:]=cross(w)
assert s.simplify(E.H*O(sum([a*b for a,b in zip(w,sigma)],s.zeros(2)))*E-I*Sw)==s.zeros(4)
assert s.expand(Sw.T*Sw)==w.dot(w)*s.eye(4)
v=s.Matrix(s.symbols('u0:3',real=True))
assert s.expand((I*cross(v)*I*cross(w)).trace())==2*v.dot(w)
print('PASS Choi basis, skew structure, translation pairing')
t=s.symbols('t',real=True)
R=[s.diag(1,t),s.Matrix([[0,s.sqrt(1-t**2)],[0,0]])]
# Write the second rank-one term explicitly to work polynomially on [0,1].
J=O(R[0])*ket*ket.T*O(R[0])+(1-t*t)*s.diag(0,0,s.Rational(1,2),0)
A=s.simplify((E.H*J*E).applyfunc(s.re))
assert s.simplify(A-s.diag((1+t)**2,1-t*t,1-t*t,(1-t)**2)/4)==s.zeros(4)
assert s.expand((J*J).trace()-(1+t**4)/2)==0
print('PASS amplitude damping equality')
a,b,c,e=s.symbols('a b c e',real=True)
def f(z): return z*z+(1-z)**2
z=a+e
assert s.expand((a*a+b*b+c*c+e*e+4*a*e-f(z)-2*(a*e-b*c)).subs(c,1-a-b-e))==0
assert s.expand((b*c-a*e-a*(1-2*z)-(a-b)*(a-c)).subs(c,1-a-b-e))==0
Z=s.symbols('Z',real=True)
up=f(Z)-2*a*(Z-a)+(1-Z)**2/2
assert s.expand(s.diff(up,Z)-(5*Z-3-2*a))==0
assert s.simplify((5*Z-3-2*a).subs(Z,a+(1-a)/3)-4*(a-1)/3)==0
s0=s.symbols('s0',real=True,positive=True)
z0=s0**2+(1-s0)**2
assert s.expand(f(z0)-(1+(2*s0-1)**4)/2)==0
assert s.expand(up.subs({Z:z0,a:s0**2})-f(z0))==0
gamma=(1-(2*s.sqrt(a)-1)**4)/2
assert s.simplify(s.diff(gamma,a,2).subs(a,s0*s0)+(2*s0-1)**2*(4*s0+1)/s0**3)==0
assert s.expand(gamma.subs(a,1)-0)==0
assert s.diff(gamma,a).subs(a,1)==-2
print('PASS sorted spectrum bounds, concavity and expansion')
