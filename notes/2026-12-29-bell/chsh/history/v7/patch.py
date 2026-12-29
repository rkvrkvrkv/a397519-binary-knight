"""Local gluing proof. Rational boxes and formal matrix identities, no floating point."""
from fractions import Fraction as F
from math import isqrt
import sympy as sp

if not __debug__: raise RuntimeError("Run without -O")

def root(x):
    m=10**14
    w=isqrt((m*m*x.numerator)//x.denominator)
    assert F(w,m)**2<=x<F(w+1,m)**2
    return F(w,m),F(w+1,m)
Q1,Q2=root(F(2))
R1,R2=1/Q2,1/Q1
L=F(62,25)
mins=[F(1)]*2
for i in range(150):
    u=F(34224+i,100000)
    U=u+F(1,100000)
    q,Q=1-U,1-u
    s=(2+(1-R2)*q)/(Q2-1)
    S=(2+(1-R1)*Q)/(Q1-1)
    assert s-R2*Q > 4
    assert 1-(1-R1)*Q>Q
    B=R1*L*root(q)[0]
    assert 0<B<R2*L*root(Q)[1]<s
    C=(S-B)**2/(s-R2*Q)
    minus=2*s-(1+R2)*L**2
    plus=(1-2*U+R1)*L**2-2*C
    assert minus>F(".08") and plus>F(".05")
    mins=[min(t,v) for t,v in zip(mins,[minus,plus])]
print('PASS: rational lower bounds times 10^6',*[int(t*10**6) for t in mins])
X=sp.Matrix([[0,1],[1,0]])
Z=sp.diag(1,-1)
Y=sp.I*X*Z
kron=sp.kronecker_product
XX,XZ,ZX,ZZ,YY=[kron(a,b) for a,b in [(X,X),(X,Z),(Z,X),(Z,Z),(Y,Y)]]
eye=sp.eye(4)
p=(eye+XX)/2
n=eye-p
a,b,g,x,l,v=sp.symbols('a b g x l v',real=True)
W=a*ZX+b*XZ
def zero(A):
    assert A.applyfunc(sp.expand)==sp.zeros(*A.shape)
zero(p*W*p)
zero(p*(ZZ+YY))
zero(p*W*n*W*p-p*((a*a+b*b)*eye+2*a*b*YY))
z1,z2,z3,y1,y2,y3=sp.symbols("z1 z2 z3 y1 y2 y3",real=True)
J=((z1-sp.I*y1)*X+(z2-sp.I*y2)*Z+(z3-sp.I*y3)*Y)/2
assert (Z-sp.I*Y)/2==sp.Matrix([[1,-1],[1,-1]])/2
D=g*(Y*J+J*Y)+x*(X*J-J*X)-2*J
assert sp.expand(sp.re(sp.trace(Z*D))/2-x*y3+z2)==0
for sign in [1,-1]:
    assert sp.expand((1+sign*x*v)**2-(x+sign*v)**2-(1-x*x)*(1-v*v))==0
print("PASS: Choi, Stinespring and parity Schur identities")
s,B,H,d,y,lmbda=sp.symbols("S B H d y L",positive=True)
R=sp.sqrt(2)/2
G=s-d-(s-B)**2/H
F1=y-s+R*lmbda**2-(s-B)**2/H
assert sp.simplify((G-F1).subs(y,lmbda**2-d)-2*s+(1+R)*lmbda**2)==0
assert sp.simplify((G+F1).subs(y,lmbda**2-d)+2*d-(1+R)*lmbda**2+2*(s-B)**2/H)==0
print("PASS: Schur margins")

