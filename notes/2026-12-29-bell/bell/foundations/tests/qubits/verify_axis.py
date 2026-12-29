"""Exact symbolic checks of the elementary I3322 argument and direct numerical
evaluation of attained strategies. Python 3 + SymPy. Never use -O."""
if not __debug__: raise ValueError('assertions required')
import sympy as m
from math import cos,sin,asin,atan,sqrt,pi
from itertools import product
def zero(x):assert m.cancel(x)==0,x
a,b,c,x,y,z=m.symbols('a b c x y z')
def S(a,b,c,x,y,z):
    return (a-c)*(x+y)+b*(y-x)+(a+c)*z+a-c-x-y-4
def prob(a,b,c,x,y,z):
    a,b,c,x,y,z=((1+t)/2 for t in (a,b,c,x,y,z))
    return -a+a*(x+y+z)-(1-b)*y-(1-c)*z-b*x-c*(x+y)
s=S(a,b,c,x,y,z)
zero(s-4*prob(a,b,c,x,y,z))
for q in [(-x,z,y,-a,c,b),(-c,b,-a,x,y,-z),(a,-b,c,y,x,z)]:
    zero(s-S(*q))
zero(s.subs(a,1)-(b*(y-x)-c*(x+y)+(1+c)*(z-1)-2))
zero(s.subs(b,1)-(a*(y+z)+c*(z-y)+(a-c-2)*(x+1)-2))
assert max(S(*q) for q in product([-1,1],repeat=6))==0
print("Bell functional, symmetry and CHSH reductions OK")
F,G,J,D,P,w,k=m.symbols('F G J D P w k')
zero(((G**2-1)*(J-G**2)/G-(F**2-1)*(J-F**2)/F)/(G-F)-
     ((F*G+1)*(F*G+J)/(F*G)-(F+G)**2))
ss=(P+1)*(P+J)/P
zero((P+1)**2-ss-(P+1)*(P**2-J)/P)
zero(P*(ss-2*P-2-w+(D-1)**2).subs(J,D**2+w)-(2*P*D*(D-1)-(P**2-D**2-w)))
Z=P+1+2*(P+1)*w+w**2
U=P*(P+1)*(P+w)/Z
zero((U*(P+1+w)**2/P**2)-ss.subs(J,U+w))
V=U-(P**2-w-U)*(P+1+w)/(2*P*w)
zero(4*P**2*Z**2*(V**2-U)-(P+1+w)**2*(P**2-w-1)*
     (P**2*(w**2-6*w-3)-4*P*(w+1)**2-(w+1)**3))
zero(m.diff((1+k)*(2-k+k*k/3)**2,k)+5*k*(1-k)*(k*k-3*k+6)/9)
print("Stationary factorization and derivative OK")
def score(k):
    tau=sqrt(1-k*k)
    lam=(sqrt(9+16*k*k)-3)/4
    t=atan(k*tau/(4+2*lam-tau*tau))
    p=asin((k*cos(t)+tau*sin(t))/2)
    C=p-t;D=p+t
    # Directions in the xz plane by signed angle from the Schmidt axis z
    A=(C,pi/2,pi-C); B=(-D,D,pi/2)
    def joint(a,b):
        return (1+tau*(cos(a)+cos(b))+cos(a)*cos(b)+k*sin(a)*sin(b))/4
    def single(a):return (1+tau*cos(a))/2
    val=-single(A[0])+sum(joint(A[0],x) for x in B)
    val-=sum(single(B[j])-joint(A[j],B[j]) for j in (1,2))
    val-=sum(joint(A[i],B[j]) for i in (1,2) for j in range(i))
    return val
err=max(abs(score(j/1000)-(sqrt(9+16*(j/1000)**2)-3)/8) for j in range(1001))
assert err<1e-13
print("1001 direct probability examples, max floating point error",err)

