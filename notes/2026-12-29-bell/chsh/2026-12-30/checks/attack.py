"""Finite attack on the full qutrit channels, incl. a labelled negative control."""
import numpy as np
from math import *
assert __debug__
rng=np.random.default_rng(20261230)
X=np.array([[0,1.],[1,0]]);Z=np.diag([1.,-1])
I=np.eye(2)
def R(a):return cos(a)*Z+sin(a)*X
def ket(a):return np.array([cos(a/2),sin(a/2)])
def embed(a):
 z=np.eye(3);z[:2,:2]=a;return z
def polar(a):
 u,_,v=np.linalg.svd(a.reshape(-1,3),full_matrices=False)
 return (u@v).reshape(-1,2,3)
def rnd():
 return polar(rng.normal(size=(6,2,3))+1j*rng.normal(size=(6,2,3)))
def exact(A,b):
 c=np.zeros((6,2,3),complex);c[0,:,:2]=A;c[1,:,2]=ket(b);return c
def const():
 c=np.zeros((6,2,3),complex);c[:3,0,:]=np.eye(3);return c
def action(A,B,data):
 # filtered amplitude for each pure component, pair of environment labels
 T=np.einsum('iab,kbd,jad->kij',A,data,B)
 return float(np.vdot(T,T).real/2)
def advance(A,B,data):
 # positive quadratic form at fixed B, constrained power iteration by polar factor
 g=np.einsum('kbd,jad->kjab',data,B).reshape(-1,6)
 return polar(A.reshape(-1,6)@ (g.T@g.conj()))
for G,r,y in [(0,.757707111759526,2.02071485676204649),(.0005,.7516730547254415,2.020708788521544),(.002,.732,2.0206093219697343)]:
 d=y-2*r;alpha=acos((2-r*y)/d);om=acos((4-y-2*r)/d);eta=2*alpha+om
 theta=acos(cos(alpha)/sqrt(2-r*r));phi=atan2(d*sin(alpha),4-d*cos(alpha))
 z=atan2(2*sqrt(2-r*r)*sin(theta),2*cos(alpha)-d)
 rho=alpha+phi;U=2*sin(z)/sin(rho);V=2*sin(z)/sin(om)
 q=cos(z)-U*(1-cos(rho))-V*(1-cos(om))/2;N=1+2*U+V+q;tau=2*G*N/(1+2*G)
 data=np.zeros((5,3,3));data[0,:2,:2]=R((eta+z)/2)/sqrt(2)
 data[1,:2,:2]=(Z@X)*sqrt((q-tau)/2)
 data[2,:2,2]=data[3,2,:2]=sqrt(U)*ket(-phi);data[4,2,2]=sqrt(V)
 data/=sqrt(N-tau);D=data.reshape(5,9);state=D.T@D
 A0=embed(Z);A1=embed(R(acos(-r)));W=np.kron(A0,A0+A1)+np.kron(A1,A0-A1)
 score=(W*state).sum();assert abs(score-y-2*d*G)<2.e-14 and abs(np.trace(state)-1)<1.e-14
 a=exact(I,eta-alpha);b=exact(R(eta/2),alpha)
 assert abs(action(a,b,data)-.5-G)<1.e-14 and abs(action(const(),const(),data)-.5)<1.e-14
 # leak a flag for just the singlet: allow separate Alice rotation on it
 alt=exact(b[0,:,:2]@(Z@X).T,0)
 leak=action(alt,b,data[1:2])+action(a,b,data[[0,2,3,4]])
 assert abs(leak-.5-G-(q-tau)/(N-tau))<1e-14
 v=[]
 for it in range(72):
  if it<24:A,B=rnd(),rnd()
  else:
   aa,bb=(a,b) if it<48 else (const(),const())
   rad=10**rng.uniform(-5,-.4)
   A=polar(aa+rad*rnd());B=polar(bb+rad*rnd())
  start=action(A,B,data)
  for t in range(240):
   A=advance(A,B,data);B=advance(B,A,data.transpose(0,2,1))
  assert np.linalg.norm(np.einsum('iab,iac->bc',A.conj(),A)-np.eye(3))<1e-12
  v.append(action(A,B,data))
  assert v[-1]>=start-1e-12
 print('gain',G,'r',r,'score',score,'given strategy',action(a,b,data),'flag leak',leak,'best found',max(v),'worst local optimum',min(v),'starts',len(v))
 assert max(v)<.5+G+1e-11
print('PASS numerical attack only. Last line tests fixed r=.732, not the global maximizer.')
