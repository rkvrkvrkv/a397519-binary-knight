"""Audit the folding and the projected operator using all 576 basis pairs.
No numerical tolerance. Group and matrix entries fit comfortably in int64."""
import numpy as np
from itertools import product
if not __debug__:raise RuntimeError('Assertions required')
I=np.eye(3,dtype=np.int64)
H=I[[1,0,2]].copy();H[2]*=-1
X,Y,C=map(np.diag,([1,-1,-1],[-1,-1,1],[1,1,-1]))
D=np.array([[1,1],[1,-1]])
O=np.zeros((2,3,3),dtype=np.int64)
O[0,2,2]=2;O[1,:2,:2]=D # 2O in the basis 1, sqrt(2)
def group():
 for r,d,e,f in product(range(2),repeat=4):
  m=(I,Y)[e]@(I,C)[f]
  yield r,d,(I,H)[r]@(I,X)[d]@m,(I,X)[r]@(I,H)[d]@m
G=list(group())
def ext(U):
 M=np.eye(4,dtype=np.int64);M[1:,1:]=U;return M
E=np.eye(24,dtype=np.int64).reshape(24,2,3,4)
def direct(j,l):
 B=np.zeros((2,24,24,4,4),dtype=np.int64)
 for r,d,U,V in G:
  assert np.array_equal(U.T@O@V,O)
  a=E[:,j^r]@ext(U);b=E[:,l^d]@ext(V)
  for t in (0,1):B[t]+=(a.transpose(0,2,1)[:,None]@O[t])@b[None,:]
 return B
def projected():
 T=np.zeros((2,24,24,4,4),dtype=np.int64)
 for i in [0,3]:
  q=E[:,:,:,i].sum(axis=1)
  T[:,:,:,i,i]=4*(q@O@q.T)
 def gamma(A,B):
  trial=np.zeros((2,24,24),dtype=np.int64)
  for a,b in product([0,1],repeat=2):
   P=E[:,a^A,:,1+a];R=E[:,b^B,:,1+b]
   trial[0]+=D[a,b]*8*np.outer(P[:,2],R[:,2])
   trial[1]+=D[a,b]*4*(P[:,:2]@D@R[:,:2].T)
  return trial
 for a,b in product(range(2),repeat=2):T[:,:,:,a+1,b+1]=D[a,b]*gamma(a,b)
 return T
def test():
 T=projected()
 for j,l in product(range(2),repeat=2):
  U=(I,H)[j]@(I,X)[l];V=(I,X)[j]@(I,H)[l]
  assert np.array_equal(ext(U).T@direct(j,l)@ext(V),T)
  for a,b in product(range(2),repeat=2):
   x=a^j;y=b^l
   assert np.array_equal(U.T@(D[x,y]*np.outer(I[x],I[y]))@V,D[a,b]*np.outer(I[a],I[b]))
 print('PASS: 4 label pairs x 24 x 24 independent affine basis directions and all CHSH monomials')
if __name__=='__main__':test()
