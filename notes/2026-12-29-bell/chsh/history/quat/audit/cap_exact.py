"""Uniform proof in three variables. Run with Python and NumPy."""
import numpy as np
from math import comb,factorial
from functools import lru_cache
if not __debug__:raise RuntimeError('Assertions required')
def array(x):return np.array(x,dtype=object)
def positive(u,v):
 if u>=0:return v>=0 or u*u>=2*v*v
 return v>=0 and 2*v*v>=u*u
def Q(U):return array([2*U[1],U[0]])
def pair(U,V):
 a,b=U;c,d=V
 return array([np.outer(a,c)+2*np.outer(b,d),np.outer(a,d)+np.outer(b,c)])
def sq(U):
 a,b=U
 return array([conv(a,a)+2*conv(b,b),2*conv(a,b)])
def conv(a,b):
 n=len(a)
 v=np.zeros((2*n-1,2*n-1),dtype=object)
 for (i,j),val in np.ndenumerate(a):
  if val:v[i:i+n,j:j+n]+=val*b
 return v
def plus(a,b):return array([a,b])
def vec(*a):
 y=np.zeros(9,dtype=object);y[:len(a)]=a;return y
def pmul(a,b):return np.convolve(a,b)[:9]
def block(R,J):
 # r=R/J. u=r (1-x^2)(1-3x^2/4), v=(1-x)/(1+51x/50+4x^2/25+2x^3-x^4)
 u=R*vec(4,0,-7,0,3);a=4*J
 v=vec(50,-50);b=vec(50,51,8,100,-50)
 u2=pmul(u,u);v2=pmul(v,v);b2=pmul(b,b)
 A=vec(a*a)+u2;C=vec(a*a)-u2;B=b2+v2;D=b2-v2
 # length 17
 mul=np.convolve
 den=mul(A,B);s=mul(C,B);d=mul(A,D);y=mul(C,D);h=4*a*mul(pmul(u,v),b)
 def lift(z):return plus(mul(z,array([1,0,3])),mul(z,array([0,0,-2])))
 N=lift(den);S=lift(s);V=lift(d);Y=lift(y);T=lift(h)
 co=plus(mul(den,array([1,0,-3])),mul(den,array([0,0,2])))
 si=plus(mul(den,array([0,-2,0])),mul(den,array([0,2,0])))
 # 8k = (2+(1-Q/2)*(1-r^2)^2/(1+r^2)^2)*(1+Q)
 m=(J*J+R*R)**2;l=(J*J-R*R)**2
 # 2m (8k) = 4m+(4m+l)Q
 def k8(F):return 4*m*F+(4*m+l)*Q(F)
 for e in [1,-1]:
  P=pair(N,N)
  H=Q(k8(P))+2*m*(pair(T,T)+e*pair(Y,Y)-3*P)
  Z=m*Q(pair(S,S)+e*pair(V,V))-k8(pair(co,co)+e*pair(si,si))
  X=m*Q(pair(V,S)+e*pair(S,V))-k8(pair(si,co)+e*pair(co,si))
  JY=2*m*(pair(T,Y)+e*pair(Y,T))
  yield H,sq(H)-sq(Z)-sq(X)-sq(JY)
@lru_cache(None)
def convert(n):
 return array([[comb(n-i,j-i) if i<=j else 0 for i in range(n+1)] for j in range(n+1)])
@lru_cache(None)
def half(n):
 return [array([[2**(n-j)*comb(n-i,j-i) if i<=j else 0 for i in range(n+1)] for j in range(n+1)]),
         array([[2**j*comb(i,j) if j<=i else 0 for i in range(n+1)] for j in range(n+1)])]
def rec(B,level=0):
 n=len(B[0])-1
 bad=set()
 for j,(u,v) in enumerate(zip(B[0].flat,B[1].flat)):
  if not positive(u,v):
   a,b=divmod(j,n+1)
   if (a,b) not in [(1,1),(n-1,n-1)]:break
   bad.add(a)
 else:
  if all(positive(*(2*B[:,a+j,a-j]+B[:,a,a])) for a in bad for j in (1,-1)):
   return 1,level,len(bad)
 assert level<18
 out=[rec(m@B if level%2==0 else B@m.T,level+1) for m in half(n)]
 return sum(r[0] for r in out),max(r[1] for r in out),sum(r[2] for r in out)
def interpolation(n):
 # columns are integer-scaled Lagrange polynomials at i/n. Common factor n!
 prod=[]
 for i in range(n+1):
  p=array([(-1)**(n-i)*comb(n,i)])
  for j in range(n+1):
   if j!=i:p=np.convolve(p,array([-j,n]))
  prod.append(p)
 T=convert(n)@array(prod).T
 for j in range(n+1):
  assert np.array_equal(T@array([i**j for i in range(n+1)]),convert(n)[:,j]*factorial(n)*n**j)
 return T
def main():
 # Single-angle numerators are quadratic in r. k introduces an additional quartic.
 # Sector traces have degree <= 8 in r. Determinants have degree <= 16.
 n=16
 polys=[list(block(3*i,11*n)) for i in range(n+1)]
 for e in range(2):
  for det in [0,1]:
   p=array([v[e][det] for v in polys])
   m=p.shape[-1]-1
   T=convert(2*m)
   mesh=(interpolation(n)@p.reshape(n+1,-1)).reshape(p.shape)
   results=[]
   for idx,u in enumerate(mesh):
    v=np.zeros((2,2*m+1,2*m+1),dtype=object)
    for j in range(m+1):v[:,j:j+m+1,j]=u[:,:,j]
    try:results.append(rec(T@v@T.T))
    except AssertionError:print('fail',e,det,idx);raise
   print('sector',1-2*e,'det' if det else 'trace','degree',m,'leaves',sum(t[0] for t in results),'depth',max(t[1] for t in results),'corner',sum(t[2] for t in results),flush=True)
 print('PASS for all 0 <= r <= 3/11')
if __name__=='__main__':main()
