"""Finite exact algebra checks for main.tex. The measure arguments require separate review."""
import sympy as s

I, Q = s.I, s.sqrt(2)
X = s.Matrix([[0,1],[1,0]])
Z = s.diag(1,-1)
Y = s.Matrix([[0,-I],[I,0]])
XX, ZZ, YY, XZ, ZX = [s.kronecker_product(A,B) for A,B in
                      [(X,X),(Z,Z),(Y,Y),(X,Z),(Z,X)]]
P, R = (XX+ZX)/Q, (XX-ZX)/Q
pos, neg = (s.eye(4)+YY)/2, (s.eye(4)-YY)/2
T = (s.eye(4)+YY+(XX+XZ+ZX-ZZ)/Q)/4
assert P*P == R*R == s.eye(4)
assert P*R+R*P == s.zeros(4)
assert pos*(s.eye(4)+P)/2 == T
assert T.trace() == 1
# Formal variables for cos and sin at displacements x,y.
cx,sx,cy,sy = s.symbols('cx sx cy sy')
ca,sa,cb,sb = (cx-sx)/Q,(cx+sx)/Q,(cy-sy)/Q,(cy+sy)/Q
W = 2*(ca*cb*XX+ca*sb*XZ+sa*cb*ZX-sa*sb*ZZ)
def dx(A):
    return cx*A.diff(sx)-sx*A.diff(cx)
def test_zero(A):
    assert A.applyfunc(s.expand) == s.zeros(*A.shape)
for proj, target, coeff in [
    (pos, 2*Q*(cx*cy*P+sx*sy*R),sy),
    (neg, -2*Q*(cx*sy*P+sx*cy*R),-cy)]:
    test_zero(proj*(W-target))
    test_zero(proj*(sx*W+cx*dx(W)-2*Q*(sx**2+cx**2)*coeff*R))
# In the plus sector both label reflections fix P and reverse R.
H=(X+Z)/Q
for U in [s.kronecker_product(H,X),s.kronecker_product(X,H)]:
    test_zero(U*YY*U-YY)
    test_zero(pos*(U*P*U-P))
    test_zero(pos*(U*R*U+R))
test_zero(neg*(s.kronecker_product(H,X)*R*s.kronecker_product(H,X)+R))
print("PASS: score sectors, stationarity multipliers and reflection actions")
v=s.Matrix(s.symbols('v0:3'))
w=s.symbols('w')
cross=s.Matrix([[0,-v[2],v[1]],[v[2],0,-v[0]],[-v[1],v[0],0]])
rot=(w**2-v.dot(v))*s.eye(3)+2*v*v.T+2*w*cross
test_zero(rot*rot.T-(w**2+v.dot(v))**2*s.eye(3))
assert s.expand((w**2+v.dot(v)+s.trace(rot))/4-w**2)==0
B=s.Matrix(3,3,s.symbols('B0:9'))
def pairing(A,B):
    return s.trace(A.T*B)/4
b=s.Matrix([pairing(cross.diff(vi),B) for vi in v])
assert s.expand(pairing(rot,B)-(w**2+v.dot(v))*pairing(s.eye(3),B)
        -2*w*b.dot(v)-2*pairing(v*v.T-v.dot(v)*s.eye(3),B))==0
h=s.symbols("h")
assert s.expand(2*h*b.dot(v)-v.dot(v)+(v-h*b).dot(v-h*b)-h*h*b.dot(b))==0
print("PASS: quaternion loss, torque factors and quadratic coefficient")
