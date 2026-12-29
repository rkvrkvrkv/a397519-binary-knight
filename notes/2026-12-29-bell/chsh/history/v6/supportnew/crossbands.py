"""Supplementary direct Pauli calculations. Floating point, not part of exact proof."""
import numpy as np
X=np.array([[0,1],[1,0]]);Y=np.array([[0,-1j],[1j,0]]);Z=np.diag([1,-1]); I=np.eye(2)
P=np.array([X,Z,Y]); H=np.array([[1,1,0],[1,-1,0],[0,0,np.sqrt(2)]])/np.sqrt(2)
def matrix(X,Y):
 return sum(H[i,j]*np.kron(X[i],Y[j]) for i in range(3) for j in range(3))
def chsh(a,b):
 A=np.array([np.cos(a)*X+e*np.sin(a)*Z for e in [1,-1]])
 B=np.array([np.cos(b)*X+e*np.sin(b)*Z for e in [1,-1]])
 return np.kron(A[0],B[0]+B[1])+np.kron(A[1],B[0]-B[1])
def test(a,b,k,U,V,spin=False):
 T=0
 for e in ([1,-1] if spin else [1]):
  x=np.array([np.einsum('i,ijk->jk',u,P)+e*d*I for u,d in zip(*U)])
  y=np.array([np.einsum('i,ijk->jk',v,P)+e*d*I for v,d in zip(*V)])
  T=T+matrix(x,y)
 if spin:T=T/2
 return np.linalg.eigvalsh((4*k*2.0726-1)*np.eye(4)+T-4*k*chsh(a,b))[0]
def dia(a,theta):
 c=np.cos(theta);s=np.sin(theta)
 return np.array([[c,-s,0],[s,c,0],[0,0,1]])@np.diag([1,a,a])
T=np.sqrt(2)-1
rng=np.random.default_rng(123)
stats=[1.]*6
for x,y in rng.random((200,2)):
 for j,l in ((0,0),(1,0),(0,1),(1,1)):
  F=np.array([[0.,1,0],[1.,0,0],[0.,0,1]])
  U=F if j else np.eye(3);V=F if l else np.eye(3)
  a=2*np.arctan(T*x); b=2*np.arctan(T*y)
  a=np.pi/2-a if j else a;b=np.pi/2-b if l else b
  A=2*x-x*x if j==0 or x<.6 else 1
  B=2*y-y*y
  R=test(a,b,.65,(U@dia(A,0)@U,[0]*3),(V@dia(B,2*np.arctan(.11*(1-y)))@V,[0]*3))
  stats[0]=min(stats[0],R+(.275 if j and x<.6 else -.023))
  for d,t,k,edge,gap,low,i in ((.9,[.049,.155],.618,.8125,.003,.66,1),(.93,[.07,.23],.62,1.,.035,.94,2)):
   A=x+(d if not j else 1.)*x*(1-x); B=y+(d if not l else 1.)*y*(1-y)
   r=2*np.arctan(t[j]*(1-x)); z=2*np.arctan(t[l]*(1-y))
   R=test(a,b,k,(U@dia(A,r)@U,[0]*3),(V@dia(B,z)@V,[0]*3))
   stats[i]=min(stats[i],R+(low if j*l and max(x,y)<edge else -gap))
  def local(u,v,F):
   r,t=2*np.arctan([u,v])
   return (F@np.diag([np.cos(r),np.cos(t),np.cos(r)*np.cos(t)])@F,[0,0,np.sin(r)*np.sin(t)])
  A=local(.295+.012*x-.835*x*x,1-x*(2.367-2.2*x+1.718*x*x),U) if x<=.6 else (np.eye(3),[0]*3)
  B=local(.276-.053*y-.223*y*y,1-y*(1.988-1.35*y+.362*y*y),V)
  R=test(a,b,.786,A,B,spin=True)
  stats[3]=min(stats[3],R+(.38 if x>.6 else -.015))
 for high in [False,True]:
  i=248+167*x;j=415*y
  a,b=2*np.arctan(np.array([i,j])/1000); b=np.pi/2-b if high else b
  q,s=2*np.arctan([.23*(1-y),(1-y)/(1+y)])
  A=dia(1.,2*np.arctan(.25*(i/415-1)))
  B=(np.diag([np.cos(q)*np.cos(s),np.cos(q),np.cos(s)]),[np.sin(q)*np.sin(s),0,0]) if high else (np.diag([1,2*y-y*y,2*y-y*y]),[0]*3)
  R=test(a,b,.645,(A,[0]*3),B)
  stats[4]=min(stats[4],R-.003)
  delta=2*np.arctan(.3)
  for e in [1,-1]:
   out=H@np.array([np.cos(delta),e*np.sin(delta),0.])
   score=2*(np.cos(b)*X+e*np.sin(b)*Z)
   pulled=np.array([np.einsum('i,ijk->jk',v,P)+d*I for v,d in zip(*B)])
   R=(4*.645*2.0726-1)*I+np.einsum('i,ijk->jk',out@H,pulled)-4*.645*score
   stats[5]=min(stats[5],np.linalg.eigvalsh(R)[0]-.003)
print('Direct full operators, minima above margins:',[float(x) for x in stats])
assert min(stats)>0
