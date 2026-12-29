"""Singular corner (0,0). Determinant certificate on the triangle y <= x."""
from math import comb
import numpy as np
from cap_exact import rec,convert,positive,conv,array
def triangle(C):
 n=C.shape[-1]-1
 assert all(positive(a,b) for a,b in zip(C[0,0].flat,C[0,1].flat))
 # x,y are now local increasing coordinates: reverse both scaled Bernstein lists.
 # Inverse of the scaled Bernstein transform.
 T=array([[(-1)**(j-i)*comb(n-i,j-i) if i<=j else 0 for i in range(n+1)] for j in range(n+1)])
 assert np.array_equal(T@convert(n),np.eye(n+1,dtype=object))
 F=T@C[:,:,::-1,::-1]@T.T
 def sq(X):
  a,b=X
  return array([conv(a,a)+2*conv(b,b),2*conv(a,b)])
 U=sq(F[0])-sq(F[1])-sq(F[2])
 assert np.array_equal(U,U.transpose(0,2,1))
 V=np.zeros((2,4*n+1,4*n+1),dtype=object)
 for j in range(2*n+1):V[:,j:j+2*n+1,j]=U[:,:,j]
 m=convert(4*n)
 return rec(m@V@m.T)
if __name__=='__main__':
 import check as c
 c.init('cap.json')
 for e,C in c.blocks(0,0):
  print(e,triangle(C),flush=True)
