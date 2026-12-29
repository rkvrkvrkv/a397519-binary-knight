"""Diagnostic independent check of the pointwise scalar inequalities.
Not used as proof. Includes tilted signatures and arbitrary extreme channels.
"""
import numpy as np
rng=np.random.default_rng(30)
R=2**-.5
v=.211;w=.199
O=np.array([[R,R,0],[R,-R,0],[0,0,1.0]])
E=np.eye(3)[:,:2];L=O[:2,:2]
def rotation():
 Q,R=np.linalg.qr(rng.normal(size=(3,3)))
 Q=Q*np.sign(R.diagonal())
 Q[:,2]*=np.sign(np.linalg.det(Q))
 return Q
def channel():
 x,y=rng.random(2)
 if rng.random()<.2:x=y=1.
 if rng.random()<.2:x=y=0.
 A=rotation(); B=rotation()
 return A[:,2]*np.sqrt((1-x*x)*(1-y*y)),(A*np.array([x,y,x*y]))@B
def lists():return [channel() for _ in range(3)]
def data(X,Bob):
 (d0,M0),(d1,M1),(dc,Mc)=X
 P=np.column_stack((M1[:,0],M0[:,1]))
 y=(M0[:,2]+M1[:,2])/2
 Q=Mc[:,:2];h=Mc[:,2]
 if Bob:P,y,Q,h=O@P@L,O@y,O@Q@L,O@h
 return np.concatenate((np.sqrt(R/2)*P.ravel(),y)), np.concatenate((w/np.sqrt(2*R)*Q.ravel(),v*h)), 1.-np.linalg.norm(dc)
def gain(p,q,C):
 return p[0]@O@q[0]-1+np.trace(p[1].T@O@q[1]@C.T)
errs=np.array([-1.e100,-1.e100])
for _ in range(5000):
 X,Y=lists(),lists()
 A,U,p=data(X,False);B,V,q=data(Y,True)
 G=0
 for i in range(2):
  G+=v*(gain(X[i],Y[2],O)+gain(X[2],Y[i],O))/2
  for j in range(2):
   C=np.diag([0.,0.,-1.]);C[i,j]=(-1)**(i*j);C[1-i,1-j]=(-1)**(i*j+i+j)
   G+=gain(X[i],Y[j],C)/4
 errs=np.maximum(errs,[G+(A-U)@(B-V)+.1683679475298*(p+q)/2,G-.5*(A-B)@(A-B)+.1774963923339*(p+q)/2])
assert max(errs)<1e-10
print('5000 independent pointwise checks, maximal excesses',errs)
