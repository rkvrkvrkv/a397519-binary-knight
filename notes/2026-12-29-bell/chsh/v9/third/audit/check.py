"""Rigorous two-variable check for the centre-mass certificate.
Requires Python 3, SymPy and NumPy. No floating-point arithmetic.
Run without -O. Power coefficients are integers after common clearing.
"""
from functools import lru_cache
from math import comb, lcm, factorial
from fractions import Fraction as Q
import numpy as np
import sympy as sp

if not __debug__: raise RuntimeError("Enable assertions")
v=sp.Symbol("v")
R=sp.Rational
eta=R(2,5)
cut=Q(503,1000)
L=R(732778,10**6)
lam=R(382874,10**5)
delta=R(15,10000)

def bernstein(row):
 return sum(R(a,100000)*comb(5,i)*v**i*(1-v)**(5-i) for i,a in enumerate(row))

alp=bernstein([234833,159811,78606,21887,-111312,-1572])
r=bernstein([132148,46218,29925,0,0,0])
q=5000*v/12071
c=(1-q*q)/(1+q*q)
s=2*q/(1+q*q)
p=1+R(429,2500)*v
F=p*p+(1-v)**2
f=1-(p-(1-v))**4/F**2
D=v*v*(1+q*q)*F**2
assert sp.cancel(s.subs(v,R(cut)))<=eta
assert D.subs(v,1)>0
assert R(24142,10000)**2-2*R(24142,10000)-1<0
assert 8*L**2 < R(2072612,10**6)**2

@lru_cache(None)
def clear(z,arm):
 if arm: return sp.Poly(sp.cancel(z.subs(v,0)),v,domain=sp.QQ)
 return sp.Poly(sp.cancel(D*z),v,domain=sp.QQ)

def arrays(ell,arm,lo,otherlo):
 # When arm is true, the first angle (v) is exactly central.
 # lo,otherlo determine the branch of J applied to the other label.
 terms=[[],[],[]]
 def add(i,t,a=sp.Integer(1),b=sp.Integer(1)):
  terms[i].append((t,clear(a,arm),clear(b,False)))
 add(0,11*L-lam/4-delta)
 add(0,lam*ell/4,f,f)
 add(1,lam/8,1+f,1+ell*f)
 add(2,lam/8,1-f,1-ell*f)
 A,B=(c,s) if ell==1 else (s,c)
 add(1,-11,c,A)
 add(2,-11,s,B)
 def side(flip,j):
  def ax(i,t,z,other=sp.Integer(1)):
   if flip:add(i,t,other,z)
   else:add(i,t,z,other)
  i=2 if flip and ell==-1 else 1
  m=eta+A
  k=eta-A if ell==-1 and j else 0
  ax(0,1,r/(2*(1-c)),m+k)
  ax(i,1,r/(2*(1-c)),k-m)
  ax(i,1,(alp-r)*c,A)
  ax(3-i,-1,alp*c*c/s+r*s,B)
 if not arm:side(False,otherlo)
 side(True,lo)
 H,Z,X=[sum((t*a.as_expr()*b.as_expr().subs(v,w) for t,a,b in ts),sp.Integer(0)) for ts in terms]
 # All three denominators are identical after multiplication by D(v)D(w)
 # or, on an arm, D(w).
 polys=[sp.Poly(z,v,w,domain=sp.QQ) for z in (H,Z,X)]
 den=lcm(*(int(z.q) for P in polys for z in P.coeffs()))
 n=max(P.degree(v) for P in polys)
 m=max(P.degree(w) for P in polys)
 out=np.zeros((3,n+1,m+1),dtype=object)
 for k,P in enumerate(polys):
  for (i,j),z in P.terms():out[k,i,j]=int(den*z)
 return out

w=sp.Symbol("w")
def prod(A):
 n,m=A.shape
 out=np.zeros((2*n-1,2*m-1),dtype=object)
 for i,j in zip(*A.nonzero()):
  out[i:i+n,j:j+m]+=A[i,j]*A
 return out

@lru_cache(None)
def affine(n,l,r):
 # v=l+(r-l)t. Normalized Bernstein coefficients of v^i, multiplied
 # by positive n! * common_denominator^n.
 M=np.zeros((n+1,n+1),dtype=object)
 q=lcm(l.denominator,r.denominator)
 a=int(l*q); b=int((r-l)*q)
 for k in range(n+1):
  for i in range(n+1):
   M[k,i]=q**(n-i)*sum(comb(i,j)*a**(i-j)*b**j*comb(k,j)*(factorial(n)//comb(n,j)) for j in range(min(i,k)+1))
 return M

def transform(A,I,J):
 n,m=A.shape
 return affine(n-1,*I)@A@affine(m-1,*J).T

@lru_cache(None)
def split(n,right):
 M=np.zeros((n+1,n+1),dtype=object)
 for i in range(n+1):
  for j in range(i+1):
   M[i,j]=comb(i,j)*2**(n-i)
 return M[::-1,::-1] if right else M
def bisect(H,G,level=0):
 if H.min()>=0 and G.min()>=0:return (1,level)
 if level>=13: raise ValueError('Subdivision unresolved')
 def subs(M):
  for i in ([0,1] if len(M)>1 else [0]):
   M1=split(len(M)-1,i)@M
   for j in (0,1):
    yield M1@split(len(M[0])-1,j).T
 parts=[bisect(h,g,level+1) for h,g in zip(subs(H),subs(G))]
 return sum(t[0] for t in parts),max(t[1] for t in parts)

def run():
 total=0
 for ell in (1,-1):
  for arm in (True,False):
   parts=[(Q(0),Q(1))] if ell==1 else [(Q(0),cut),(cut,Q(1))]
   for i,I in enumerate(parts[:1] if arm else parts):
    for j,J in enumerate(parts):
     if i>j:continue # exchange
     H,Z,X=arrays(ell,arm,i==0,j==0)
     G=prod(H)-prod(Z)-prod(X)
     count,depth=bisect(transform(H,I,J),transform(G,I,J))
     print("ell",ell,"arm",arm,"intervals",i,j,"shape",H.shape,"leaves",count,"depth",depth,flush=True)
     total+=count
 print("PASS",total,"leaves")
if __name__=="__main__":run()
