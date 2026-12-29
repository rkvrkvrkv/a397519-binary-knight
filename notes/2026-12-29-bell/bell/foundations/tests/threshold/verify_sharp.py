"""Numerical cross-check of the constructive half of 26-sharp.tex.
All operators are real in the construction. This does not certify the minimum.
The theorem defines K_m by the exact minimization, independently of this script.
"""
import numpy as np
from scipy.optimize import minimize
from numpy.linalg import norm,eigh
def data(t,r):
 m=len(t)
 J=np.ones((m,m))
 S=np.diag(1/t)
 M=S@(np.eye(m)-J/(m+4/3))@S
 T=sum(np.sqrt(np.linalg.eigvalsh(M)))**2
 A=t@t/2-2/9*(t@r)**2-8/81*sum(t**2*r**2*(1-np.cumsum(r**2)))
 return A,T
def unit(t):return t/norm(t)
def minimize_k(m):
 def unpack(x):return unit(np.exp(np.r_[x[:m-1],0.])),unit(np.exp(np.r_[x[m-1:],0.]))
 def obj(x):return np.prod(data(*unpack(x)))
 if m==1:return (np.ones(1),np.ones(1))
 rng=np.random.default_rng(m)
 res=min((minimize(obj,x,method='L-BFGS-B',bounds=[(-2,2)]*len(x),options={'ftol':1e-14}) for x in [np.zeros(2*m-2),rng.uniform(-1,1,2*m-2)]),key=lambda q:q.fun)
 return unpack(res.x)
def build(t,r,gamma):
 m=len(t);n=m+2;d=m+1
 A,B=data(t,r);K=A*B
 p=gamma**2/(9*K)
 t=t*np.sqrt(gamma/(3*A))
 a=np.r_[np.sqrt(1-t@t),t]
 U=np.zeros((n,d));V=np.zeros((n,d))
 for i,x in enumerate((t/4+r/3,t/4-r/3)):
  U[i]=np.r_[(1-x@t)/a[0],x]
 V[1]=eigh(np.outer(U[1],U[1])-np.outer(U[0],U[0]))[1][:,-1]
 for k in range(m):
  y=np.zeros(d);y[k+1]=1
  z=np.r_[np.zeros(k+2),-4/9*t[k]**2*r[k]*r[k+1:]]
  U[k+2]=(y+z/2)/(a@(y+z/2))
  V[k+2]=unit(y+z)
 w=np.r_[2/3,2/3,np.ones(m)]
 c=w@U/w.sum()
 var=(U-c).T@(w[:,None]*(U-c))
 lam,Q=eigh(var)
 sqrtvar=(Q[:,1:]*np.sqrt(lam[1:]))@Q[:,1:].T
 rho=p*np.outer(c,c)+(1-p*c@c)*sqrtvar/np.trace(sqrtvar)
 # Work with an equivalent purification factor to avoid subtractive
 # cancellation in tiny eigenvalues of rho.
 sqrt_rho=np.column_stack([np.sqrt(p)*c, Q[:,1:]*np.sqrt((1-p*c@c)*np.sqrt(lam[1:])/np.trace(sqrtvar))])
 assert np.allclose(sqrt_rho@sqrt_rho.T, rho, atol=1e-14)
 
 inv=np.linalg.inv(sqrt_rho)
 projectors=[np.eye(d)]+[np.outer(v,v) for v in V[1:]]
 M=[np.eye(d)-P+sum(projectors[i+1:]) for i,P in enumerate(projectors)]
 cost=np.array([U[i]@m0@U[i] for i,m0 in enumerate(M)])
 # exact steering formulas, stable numerics
 Hinv=(Q[:,1:]*(np.trace(sqrtvar)/np.sqrt(lam[1:])/(1-p*c@c)))@Q[:,1:].T
 q=1/(1+p*np.array([(u-c)@Hinv@(u-c) for u in U]))
 score=p*(q@(1-cost)-n+2/3+gamma)
 # direct matrix Bell objective
 raw=-norm(a@sqrt_rho)**2*(n-2/3-gamma)
 for i,u in enumerate(U):
  b=unit(inv@u);phi=sqrt_rho@b
  raw+=phi@(np.outer(a,a)-M[i])@phi
 assert max(abs(U@a-1))<1e-8
 return (sum(cost)-2/3)/gamma,(1-q)@(1-cost)/gamma,score/gamma**3,raw/gamma**3
if __name__=='__main__':
 for m in [1,2,3,4,5,6,8,12,16,24,32]:
  tr=minimize_k(m)
  A,B=data(*tr);K=A*B;value=1/(27*K)
  print('m',m,'K',round(K,10),'coefficient',round(value,11),'rescaled m^3',round(m**3*value,7),flush=True)
  if m<=6:print('t,R',*[v.round(6) for v in tr])
  if m==1:assert abs(value-7/30)<1e-12
  for g in [.01,.001,.0001]:
   result=build(*tr,g)
   print(' gamma',g,'cost/gamma,steering/gamma,score/gamma³,raw/gamma³',np.round(result,10),flush=True)
   if g==.0001:
    assert max(abs(result[i]-1/3) for i in [0,1])<.001
    assert abs(result[2]/value-1)<.001
    # Independent raw objective from a stable purification factor
    assert abs(result[3]/value-1)<.005
  a=5/18;b=16/45;alpha=1-(1-(4/(3*m+4))**.5)/m
  lower=a*alpha**2*(m-b/6)**3
  upper=a*alpha**2*m**3*(1-b*(m-1)/(2*m**2))
  assert lower<=K<=upper+1e-10
  print('Coefficient bounds',1/(27*upper),1/(27*lower))
