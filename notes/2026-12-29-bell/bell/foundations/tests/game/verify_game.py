"""Independent consistency tests of Bell-Game.
Run python3 verify_game.py with sympy installed. Finite checks of the
example supplement, not replace, the universal operator proof.
"""
import sympy as m
from itertools import product
from collections import Counter


def check(ok):
    if not ok:
        raise ArithmeticError("check failed")


def zero(x):
    if isinstance(x, m.MatrixBase):
        for y in x:
            zero(y)
    else:
        check(m.simplify(x) == 0)


# Reconstruct the score including the omitted column, bit by bit.
table = [[(0,1),(1,1),(1,0)],[(0,1),(1,1),(1,1)],[(0,1),(1,0),(1,0)]]
wins = Counter()
for bits in product(range(2), repeat=6):
    a0,P,Q,b0,b1,b2 = bits
    correct = sum((bits[3+i],bits[j]) == table[i][j]
                  for i in range(3) for j in range(3))
    ell=(1-a0)*(3-b0-b1-b2)
    check(correct-3==(P-Q)*b0+(P+Q-1)*(b1-b2)-ell)
    wins[correct]+=1
check(max(wins)==4)
print("deterministic words and affine decomposition",sorted(wins.items()))

s=m.sqrt(3)/3
b=m.sqrt(6)/3
r=s*b
z,x=m.diag(1,-1), m.Matrix([[0,1],[1,0]])
I=m.eye(2)
II=m.eye(4)
tensor=m.kronecker_product
psi=m.Matrix([b,0,0,s])
P=(I+s*z+b*x)/2
Q=(I-s*z+b*x)/2
Alice=[I,P,Q]
Bob=[(I+z)/2,(I+x)/2,(I-x)/2]
value=0
for i in range(3):
    for j in range(3):
        beta,alpha=table[i][j]
        op=tensor(Alice[j] if alpha else I-Alice[j], Bob[i] if beta else I-Bob[i])
        value+=(psi.T*op*psi)[0]
zero(value-3-2*s)
print("direct nine-cell quantum score",m.simplify(value))

# Eq. (67) in Barizien/Sekatski/Bancal, with parties exchanged.
# A1=T and A2=H commute with Z,X. Noncommutative symbols suffice.
T,H,Z,X=m.symbols('T H Z X',commutative=False)
st,ct=2*m.sqrt(2)/3,m.Rational(1,3)
lam2=1/(st**2*s**2/b**2-ct**2)
zero(lam2-3)
BSB=T*(2*Z)/s + lam2*(st*H*(2*X)/b+ct*(2*Z)/s)
S=(T*Z+Z+2*H*X)/2
zero(m.expand(BSB-4*m.sqrt(3)*S))
N0=T-Z/s
N1=H-st*X/b-ct*H*Z/s
zero(m.expand(N0+(Z-s*T)/s))
# H (1 - s D) = H - s H Z - 2s X, since H^2=1.
zero(m.expand(N1-(H-s*H*Z-2*s*X)))
print("earlier normalized Bell expression and SOS nullifiers PASS")

# Exact curve derivative via chain rule, using dR/dh=h/R.
h,R=m.symbols('h R',positive=True)
curve=(R+h)**2/4+1-h**2
zero(curve.diff(h)+h/R*curve.diff(R)-(R-h)**2/(2*R))
zero(curve.subs(R,1)-(m.Rational(4,3)-m.Rational(3,4)*(h-m.Rational(1,3))**2))
print("state-dependent curve PASS")

# All new scalar identities are polynomial modulo q^2=1-t^2.
t,q=m.symbols("t q", real=True)
C=m.Rational(3,4)*(2+m.sqrt(3))
K=4*s*C
zero(K-8*C/3+1)
zero(C*(m.Rational(8,3)-4*s)-1)
zero(9*K-27-18*m.sqrt(3))
x1,x0,y1,y0=m.symbols("x1 x0 y1 y0", nonnegative=True)
U=(K*(1-t)+m.Rational(2,3))*x1**2+K*x0**2
V=(K+m.Rational(1,3))*y1**2+K*(1+t)*y0**2
M=m.Matrix([[(K*q-r)*x1*y1,K*q*x1*y0],[K*q*x0*y1,K*q*x0*y0]])
zero(M.det()+K*q*r*x1*x0*y1*y0)
trace_norm_sq=(M.T*M).trace()-2*M.det()
a=K*(t**2-t)+1-t/3+2*r*q
zero(a-K*(t-s)**2+2*s*(1-s*t-b*q))
def on_circle(expr):
    zero(m.rem(m.expand(expr),q**2+t**2-1,q))

on_circle((q+b)**2*(a-(K-s)*(t-s)**2)+s*(t+s)**2*(t-s)**2)
zero(s*(1+(1+s)**2/b**2)-1-m.sqrt(3))
bound=(a*x1**2*y1**2 + m.Rational(2,3)*(1+t)*x1**2*y0**2
       +(m.Rational(1,3)+K*t**2)*x0**2*y1**2+K*t*(1+t)*x0**2*y0**2
       -2*q*r*x1*x0*y1*y0)
on_circle(U*V-trace_norm_sq-K*bound)
print("sharp comparison coefficients, determinant, and factorization PASS")

# Reconstruct isometry pullback, using T=z and arbitrary real qubit
# reflection H=c z+d x. This also covers non-anticommuting T,H.
c,d=m.symbols('c d',real=True)
A=tensor(z,I)
R=tensor(x,I)
T=tensor(I,z)
H=tensor(I,c*z+d*x)
p=(II+A*T)/2
J=(II-A/3-2*r*R*H)/2
L=b*(II+A)*(II+T)/4+s*R*H*(II-A)*(II-T)/4
for entry in L.T*L-p*(II-J)*p:
    zero(m.rem(m.expand(entry),d**2+c**2-1,d))
print("qubit pullback for generic relative angle PASS")

# Older article's k(t) comparison, monoticity estimates and small-t case.
g=(m.Rational(8,3)-2*s*t)*I-2*s*t*z-4*s*q*x
J=(I-z/3-2*r*x)/2
on_circle(g.det()-m.Rational(16,3)*(t-s)**2)
on_circle((g.adjugate()*J).trace()-m.Rational(8,3)*(1-s*t-b*q))
for t0,bound in [(1,m.Rational(5,4)),(m.Rational(1,3),m.Rational(2,5))]:
    k=(1+(t0+s)**2/(m.sqrt(1-t0**2)+b)**2)/4
    check(m.simplify(k<bound))
check(16*s/3>3)
m0=m.Rational(1,3)
poly=m.Rational(16,5)*(t-s)**2+16*s*t*m0
zero(poly-(m.Rational(28,27)+m.Rational(16,5)*(t-s/6)**2))
print("earlier robustness comparison PASS")
