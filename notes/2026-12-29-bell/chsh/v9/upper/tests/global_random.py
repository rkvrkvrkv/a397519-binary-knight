"""Numerical stress test only; not part of the proof. Python + NumPy."""
import numpy as np
from numpy.linalg import norm
rng=np.random.default_rng(8438)
R=np.sqrt(.5); H=np.array([[1,1],[1,-1]]); L=R*H
O=np.eye(3);O[:2,:2]=L; I=np.eye(3); I1=I[[1,0,2]]
def rot(q):
 w,P,U,V=q
 K=np.array([[0,-P,-U],[P,0,-V],[U,V,0]])
 return I+2*w*K+2*K@K
def physical(m,j): return m if j==0 else I1@m@I1
def pair(ma,mb,da,db):
 # Raw Bell correlation and translation contribution (excluding constant)
 z=0
 for j in range(2):
  for k in range(2):
   S=H[j,k]*np.outer(I[j],I[k])-H[1-j,1-k]*np.outer(I[1-j],I[1-k])-np.outer(I[2],I[2])
   A=physical(ma[j],j);B=physical(mb[k],k)
   z+=np.trace(O.T@A@S@B.T)+da[j]@O@db[k]
 return z/4
def local(m,d,x,C,D,r):
 z=0
 for side in (0,1):
  for j in (0,1):
   A=physical(m[side,j],j)
   for k in (0,1):
    for sg in (-1,1):
     f=np.sqrt(1-x*x)*I[2]+sg*x*I[k]
     state=np.sqrt(2)*sg*(C*H[k,j]*I[j]+D*H[k,1-j]*I[1-j])
     z+=f@O@(A@state+d[side,j])/16
   z+=r*np.trace(A)/4
 return z
ref=np.broadcast_to(I,(2,2,3,3));zero=np.zeros((2,2,3))
def coin(q):
 w,P,U,V=q.transpose(3,0,1,2)
 a=(w*U).mean(-1);b=(w*V).mean(-1)[:,::-1]
 c=(P*V).mean(-1);d=-(P*U).mean(-1)[:,::-1]
 def pm(z):return (z[0]+L@z[1])/2,(z[0]-L@z[1])/2
 ap,am=pm(a);bp,bm=pm(b);cp,cm=pm(c);dp,dm=pm(d)
 Z=norm(am+bm-cm-dm)**2-4*R*norm(am+cm)**2-norm(ap+bp-cp-dp)**2-4*R*norm(bp+dp)**2
 return Z,(U*U).mean(),(V*V).mean(),(P*P).mean()
def qs(shape):
 a=rng.normal(size=shape+(4,))
 return a/norm(a,axis=-1,keepdims=True)
gaps=[]
for _ in range(1000):
 q=qs((2,2,3));m=np.array([rot(v) for v in q.reshape(-1,4)]).reshape(2,2,3,3,3).mean(2)
 x=rng.random();w=rng.random();C=R*np.cos(w);D=R*np.sin(w)
 n=.01+.2*rng.random();r=rng.random()
 z=((local(m,zero,x,C,D,r)-local(ref,zero,x,C,D,r))/n+pair(*m,*zero)-pair(*ref,*zero))/2
 A=(x*C+2*r)/n;B=(x*D+2*r)/n;J=(x*(C+D)+2*r)/n
 Z,al,be,ga=coin(q)
 V=2-(m[:,:,:,:2]**2).sum()/4
 rhs=-(A-2)*al-(B-2-4*R)*be-(J-4*R)*ga-4*R*(be+ga)**2+Z/2-R*V/2
 gaps.append(rhs-z)
assert min(gaps)>-1e-11
print('global expansion slack minimum, 1000 mixture trials:',min(gaps))
# independent network expansion in arbitrary extreme channels
def ext():
 s,t=rng.random(2)
 U,V=map(rot,qs((2,)))
 M=U@np.diag([s,t,s*t])@V
 d=U[:,2]*np.sqrt((1-s*s)*(1-t*t))
 S,T,Y=M.T;E=Y-np.cross(S,T)
 assert abs(E@d)<1e-12 and abs((1-S@S)*(1-T@T)-d@d-E@E-(S@T)**2)<1e-12
 return M,d
gaps=[]
for _ in range(300):
 k=3; x=rng.random()
 G=rng.random((k,k)); G=(G+G.T)/2
 mass=rng.random(k)+.1
 n=G.sum(1)/mass
 m=np.zeros((k,2,2,3,3));d=np.zeros((k,2,2,3))
 for i in range(k):
  for side in range(2):
   for j in range(2):
    m[i,side,j],dd=ext()
    d[i,side,j]=(I1 if j else I)@dd
 full=bound=0
 for i in range(k):
  w=rng.random(); C=R*np.cos(w); D=R*np.sin(w);r=rng.random()*3
  full+=mass[i]*(local(m[i],d[i],x,C,D,r)-local(ref,zero,x,C,D,r))
  for j in range(k):
   full+=G[i,j]*(pair(m[i,0],m[j,1],d[i,0],d[j,1])-pair(*ref,*zero))
  a=(x*C+2*r)/n[i]-2+2*R;b=(x*D+2*r)/n[i]-2-2*R
  s,t,e=[1-m[i,:,:,j,j] for j in range(3)]
  g=np.sqrt(1-x*x)/n[i]
  lin=(-a*s-b*t+(r/n[i]-2)*(s+t-e)+g*d[i,:,:,2]).mean()
  V,W=[1-(m[i,:,:,:,j]**2).sum(-1) for j in range(2)]
  us,vs=[((m[i,:,:,:,j]-I[j])**2).sum(-1).mean() for j in range(2)]
  Q=np.sqrt((V*W-d[i,:,:,2]**2).mean())
  bound+=mass[i]*n[i]*(lin+R*(us+vs)+((np.sqrt(us)+np.sqrt(vs))*R+Q)**2)
 gaps.append(bound-full)
assert min(gaps)>-1e-11
print('cofactor expansion slack minimum, 300 networks:',min(gaps))
