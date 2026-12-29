"""Check the exterior operator in the parent benchmark, including its correct basis identification."""
import sympy as s
if not __debug__: raise RuntimeError("require assertions")
E=s.eye(2); R=1/s.sqrt(2)
L=R*s.Matrix([[1,1],[1,-1]])
Z=R*s.Matrix([[1,-1],[-1,-1]])
Q=s.Matrix.vstack(s.Matrix.hstack(L,Z),s.Matrix.hstack(-Z,-L))/2
assert s.simplify(Q.T*Q)==s.eye(4)/2 and Q!=Q.T
H=s.kronecker_product(L,E)
W=s.simplify(H*Q*H)
V=s.simplify(W[:2,2:]/R)
U=s.simplify(W[2:,:2]/R)
assert V.T*V==U.T*U==E
A=s.diag(E,U);B=s.diag(E,V.T)
assert s.simplify(A.T*W*B)==R*s.kronecker_product(s.Matrix([[0,1],[1,0]]),E)
print('PASS independent orthogonal identifications on the two mean-zero plane spaces')
