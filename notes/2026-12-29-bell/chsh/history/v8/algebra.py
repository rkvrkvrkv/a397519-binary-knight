"""SymPy checks of the instability and of the polar and flux identities."""
import sympy as s
import itertools
if not __debug__: raise RuntimeError("Enable assertions")
R=1/s.sqrt(2);H=R*s.Matrix([[1,1],[1,-1]])
t=4*R;r=s.Rational(4,3);z=(s.sqrt(13)-2)/3
m=s.sqrt(2-z**2);w=2*m/z;wc=t+2*r*m
assert s.simplify(w-4/w-r*r*t*t/(2*r*m))==0
assert w-t-r*r*t*t/(2*r*m+2*t)>0
assert w+t-r*r*t*t/(2*r*m)>0
assert t*(2+2*r)-(t-2)*s.Rational(17,6)<w+wc
for A,B in itertools.product(range(1,8),repeat=2):
    if A in (1,2) and B in (1,2):continue
    M=s.Matrix([[3,3,8],[3,3,8],[8,8,12]])/12
    assert sum(M[i,j] for i,j in itertools.product(range(3),repeat=2) if A>>i&1 or B>>j&1)>=s.Rational(17,6)
e=s.eye(2);P={};G=0
for i,j in itertools.product(range(2),repeat=2):
    C=(-1)**(i*j)*(e[:,i]*e[:,j].T+(-1)**(i+j)*e[:,1-i]*e[:,1-j].T)
    assert C.det()==1 and C*C.T==e
    Q=C*H
    P[i,j]=(e+Q)/2
    assert s.simplify(Q*Q)==e
    u=e[:,0]*(1-i)+s.Matrix([1,(-1)**j])/2
    G+=(u.T*P[i,j]*u)[0]/4
assert s.simplify(G-s.Rational(3,4)-R)==0 and G>r>R+s.Rational(1,2)
for i in [0,1]:
    for L in ((P[i,0]+P[i,1])/2,(P[0,i]+P[1,i])/2):
        assert s.simplify((2*L-e)**2)==e/2
print("PASS pure Bell example, all cuts of deterministic measurement patterns, instability")
a,b,l,j=s.symbols('a b l j')
assert s.expand((1-a*b)**2-(a-b)**2-(1-a**2)*(1-b**2))==0
assert s.expand((1-(l+j)**2)*(1-(l-j)**2)+j**2-(1-l*l)**2+(1+2*l*l)*j*j-j**4)==0
assert s.expand(a*a+b*b+(a*b)**2+(1-a*a)*(1-b*b)-1-2*(a*b)**2)==0
q=s.symbols('q')
f=lambda p:(1+q/2+q/2+q*q/4+(1-q*q)*s.Rational(3,4))/4
assert s.limit((f(q)-q*q*f(1))/(1-q*q),q,1)==s.Rational(9,16)
A=s.Matrix(3,3,s.symbols('a0:9'));B=s.Matrix(3,3,s.symbols('b0:9'))
assert s.expand(sum((A[i,j]-A[j,i])*(B[i,j]-B[j,i]) for i in range(3) for j in range(i))-(A.T*B-A*B).trace())==0
print("PASS polar decomposition losses, sharp constant and mixed moment")