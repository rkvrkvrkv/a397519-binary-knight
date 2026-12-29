"""Reproduce exact polynomial steps for the reverse Schur and scalar lemmas."""
import sympy as sp

r,q,a,p,u,b=sp.symbols('r q a p u b')
t=1+q;d=a-r*q;sig=r-a/t
si=r+r*r-a-u
sj=sig+sig**2-u+(r*b+q*u+d*p)/t-a*b/t**2
assert sp.cancel(t*sj-(si+r*(q-r)+t*sig**2+d*p+sig*b))==0
assert sp.cancel(t*(r*(q-r)+t*sig**2+d*sig)-r*(q*(1+q-r)-d))==0
print('Schur determinant expansion and reversed diagonal inequality OK')
k,v,U,D=sp.symbols('k v U D')
C=sp.S(2)/3
R=v*v+(1-v)**2-U
W=k*U;Q=1-W
q=Q/2-D
x=q+k*v*v
gap=2*q*q-k*(1+W)*v*v+2*k*v*(v*x-((1-v)-R/(2*(1-v)))/2)
raw=(1-3*k/2)/2+(k*k-k/2)*(2*v-1)**2/2+k*R*(1-k+2*k*v+v/(2*(1-v)))+k*k*R*R/2
assert sp.cancel(gap+2*(Q+k*v*v)*D-2*D*D-raw)==0
low=raw-k*k*R*R/2
claim=(2*v-1)**2/18+C*R*(1-C+2*C*v+v/(2*(1-v)))
delta=sp.S(3)/4-(C+k-sp.S(1)/2)*(2*v-1)**2/2-R*(1+(C+k)*(2*v-1)+v/(2*(1-v)))
assert sp.cancel(low-claim-(C-k)*delta)==0
print('Each row bound and monotone replacement OK')
t,s,Q,D1,D2=sp.symbols('t s Q D1 D2')
Q0=1-C*(t*t+(1-t)**2)
a=Q0/(2*t);b=Q0/(2*(1-t));A=sp.S(7)/4
H0=Q0**2/(4*t*(1-t))-C*(2-Q0)/2
assert sp.cancel(H0-(2*t-1)**2*(1-8*t*(1-t))/(36*t*(1-t)))==0
H1=2*a*(Q/2-D1)-a*a*t+2*b*(Q/2+D1)-b*b*(1-t)-C*(2-Q)/2
H2=2*a*(Q/2-D1)-a*a*t+2*b*(Q/2-D2)-b*b*(1-t-s)+2*A*(D1+D2)-A*A*s-C*(2-Q)/2
base=H0+(a+b+C/2)*(Q-Q0)
assert sp.cancel(H1-base-2*(b-a)*D1)==0
assert sp.cancel(H2-base-2*(A-a)*D1-2*(A-b)*D2-(b*b-A*A)*s)==0
Z=(2*t-1)**2*(8*t*(1-t)-1)/(4*(1-t)*(1+6*t*(1-t)))
assert sp.cancel(H0+C*(1-t)*(a+b+C/2)*Z)==0
Y=1-t-Z
V=2*C*Y*(a+b+C/2)+b*b-A*A+2*C*Y*(A-a)*(1-C+2*C*t+t/(2*(1-t)))+2*C*t*(A-b)*(1-C+2*C*Y)
assert sp.cancel(H0+(2*A-a-b)*(2*t-1)**2/18-(2*t-1)**2*(2-7*t*(1-t))/(108*t*(1-t)))==0
print('Both tangent inequalities and constant contractions OK')
P=-4608*t**7-1424*t**6+30898*t**5-41734*t**4+19627*t**3-2274*t**2-447*t+80
assert sp.cancel(V*432*t*(1-t)**2*(1+6*t*(1-t))-P)==0
for l,r in [(sp.S(1)/2,sp.S(3)/4),(sp.S(3)/4,sp.S(6)/7)]:
 e=sp.cancel((1+t)**7*P.subs(t,(l+t*r)/(1+t)))
 coeff=sp.Poly(e,t).all_coeffs()
 print((l,r),coeff)
 assert len(coeff)==8 and min(coeff)>0
print('All exact polynomial checks pass')
# The compact final formula d_i(M) = t d_i(M') + delta(p-sigma) + b(sigma+r/t)
r,q,a,p,u,b=sp.symbols('r q a p u b')
t=1+q;d=a-r*q;sig=r-a/t
si=r+r*r-a-u
sj=sig+sig**2-u+(r*b+q*u+d*p)/t-a*b/t**2
assert sp.cancel((t*sj-si-d*(p-sig)-b*(sig+r/t)).subs(b,q*t-a))==0
print('Compact reversed Schur identity verified')
