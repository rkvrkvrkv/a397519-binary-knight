"""Independent direct reconstruction checks. Does not replace verify.py."""
from fractions import Fraction as Q
from math import comb
from pathlib import Path
import verify as v
if not __debug__: raise RuntimeError('Assertions required')
rows=Path('repaired.txt').read_text().splitlines()
v.P1=int(rows[0].split()[1]);p=Q(v.P1,v.D)
data=[list(map(int,l.split())) for l in rows[1:]]
def direct(i,u):
 x=Q(20710678119,50000000000)*(i+u)/64
 z=[Q(1),(1-x*x)/(1+x*x),2*x/(1+x*x)]
 def lagrange(j):
  r=Q(1,v.D)
  for m in range(4):
   if j!=m:r*=Q(3*u-m,j-m)
  return r
 pars=[sum(lagrange(j)*data[i*3+j][k] for j in range(4)) for k in range(4)]
 for a,b in zip(pars[:2],pars[2:]):
  s=(1-a*a)/(1+a*a);t=(1-b*b)/(1+b*b);d=4*a*b/((1+a*a)*(1+b*b))
  assert d*d==(1-s*s)*(1-t*t)
  z.extend([d,s*t,s+t,s-t])
 return z
def evaluate(table,u):
 n=len(table)-1
 V=[sum(a*comb(n,i)*u**i*(1-u)**(n-i) for i,a in enumerate(l)) for l in zip(*table)]
 return [t/V[0] for t in V]
K=18711190000
kt=Q('1.871119')
A=[]
for i in range(64):
 tab=v.vec(data[3*i:3*i+4],i,64)
 for u in map(Q,['0','1/3','1/2','2/3','1']):
  w=direct(i,u)
  assert evaluate(tab,u)==w
  if u==Q(1,2):A.append(w)
for i in range(64):
 a,b=A[i],A[63-i]
 q,r,zp,xp,zm,xm=[t/(2*v.D) for t in v.triples(a,b,K)]
 for e,H,Z,X in [(1,q,zp,xp),(-1,r,zm,xm)]:
  F,G=(b[1],b[2]) if e==1 else (b[2],b[1])
  h=4*kt-3;z=-4*kt*a[1]*F;x=-4*kt*a[2]*G
  for s,m in [(3,p),(7,1-p)]:
   l,t=(a[s+2]+a[s+3])/2,(a[s+2]-a[s+3])/2
   L,T=(b[s+2]+b[s+3])/2,(b[s+2]-b[s+3])/2
   h+=m*(a[s]*b[s]+e*l*t*L*T)
   z+=m*(l+t)*(L+e*T)/2
   x+=m*(l-t)*(L-e*T)/2
  assert (h,z,x)==(H,Z,X)
print('320 direct rational node tests and 128 sector comparisons PASS')
