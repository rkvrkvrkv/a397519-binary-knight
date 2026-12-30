"""Exact Part XVII proof. No imports beyond the Python standard library."""
from fractions import Fraction as Q
from collections import Counter
assert __debug__
smin,smax=Q(24142,10000),Q(24143,10000)
assert (smin-1)**2<2<(smax-1)**2
# K on the lower band. Upper bound the subtracted terms separately.
# P=(1+2c)(1+c)^2, J=((1+(2-s)c)*P-1)/c.
P=[1,4,5,2]
J=[P[i+1]+(2-smin)*P[i] for i in range(3)]+[(2-smin)*P[3]]
for poly in (J,[P[i]-2*smax*[0,1,1,0][i]-smax*J[i]/16 for i in range(4)]):
 def at(x):return sum(u*x**i for i,u in enumerate(poly))
 def deriv(x):return sum(i*poly[i]*x**(i-1) for i in range(1,4))
 bc=[]
 for i in range(8):
    a=Q(i,8); b=a+Q(1,8)
    bc.extend((at(a),at(a)+deriv(a)/24,at(b)-deriv(b)/24,at(b)))
 print('low band',len(bc),'positive Bernstein coefficients, least',min(bc),float(min(bc)))
 assert min(bc)>0
assert Q(34,100)<(2-Q(14143,10000))**2
# Middle band. Entries (x,y,w) of triangular filter divided by 1000.
Ks=((815,815,0),(720,930,-235),(820,975,-123))
for x,y,w in Ks:assert x*x<10**6 and (10**6-x*x)*(10**6-y*y)>10**6*w*w
def positive(d,c,t,v,K,s):
 x,y,w=K
 # s is 10^4 times an endpoint of [smin,smax]. Each entry times 10^6.
 m=100*s
 a=m*(d-c); b=m*(d+c)-d*x*x; j=m*(d+c)-d*y*y; f=a-d*w*w
 h=-m*v; l=-m*t+d*x*y; r=-m*t; e=-d*x*w; g=m*v+d*y*w
 # matrix rows [a,h,0,l],[h,b,r,e],[0,r,j,g],[l,e,g,f].
 if a<=0:return False
 B=a*b-h*h; C=a*j; F=a*f-l*l; R=a*r; E=a*e-h*l; G=a*g
 return B>0 and B*C>R*R and (B*C-R*R)*(B*F-E*E)>(B*G-R*E)**2
def quad(i,n):
 # quadratic Bernstein entries of (1+x²,1-x²,2x) times n²
 return [(n*n+a*b,n*n-a*b,n*(a+b)) for a,b in ((i,i),(i,i+1),(i+1,i+1))]
cnt=Counter();depth=0
def verify(i,j,n):
 global depth
 depth=max(depth,n.bit_length()-1)
 p,q=quad(i,n),quad(j,n)
 # Bound gamma = 2*c*t using nonnegative product intervals on this box.
 if 4*p[0][1]*p[2][2]*q[2][2] <= p[0][0]*p[2][0]*q[2][0]:
    cnt['small']+=1;return
 if 100*p[2][1]*p[0][2]*q[0][2]>=33*p[2][0]*p[0][0]*q[0][0]:
    cnt['large']+=1;return
 for a,K in enumerate(Ks):
    if all(positive(D*H,C*H,S*T,S*V,K,m) for D,C,S in p for H,V,T in q for m in (24142,24143)):
        cnt[a]+=1;return
 assert n<4096,(i,j,n)
 for k in range(2):
    for l in range(2):verify(2*i+k,2*j+l,2*n)
verify(0,0,1)
print('middle',cnt,'depth',depth,'leaves',sum(cnt.values()),'positive matrices',18*sum(cnt[i] for i in range(len(Ks))))
print('PASS. Three filters suffice on the middle band.')

