"""Standalone proof verifier. Python 3.10+ and NumPy. Integer arithmetic only.
Usage: python check.py [proof.json] [workers]. Do not disable assertions.
"""
import numpy as np
from math import comb,isqrt
from fractions import Fraction as Fr
from functools import lru_cache
import sys,json,time,multiprocessing as multi
if not __debug__:raise RuntimeError('Assertions required')
def arr(x):return np.array(x,dtype=object)
@lru_cache(None)
def convert(n):
 return arr([[comb(n-i,j-i) if i<=j else 0 for i in range(n+1)] for j in range(n+1)])
@lru_cache(None)
def split(n):
 return [arr([[2**(n-j)*comb(n-i,j-i) if i<=j else 0 for i in range(n+1)] for j in range(n+1)]),
         arr([[2**j*comb(i,j) if j<=i else 0 for i in range(n+1)] for j in range(n+1)])]
def bern(p,n):return convert(n)[:,:len(p)]@p
def cp(p):
 def rec(b,d):
  if min(b)>=0:return 1
  assert d<22,'CP not verified'
  return sum(rec(m@b,d+1) for m in split(len(b)-1))
 return rec(bern(p,len(p)-1),0)
def mul(p,q):return np.convolve(p,q)
def const(c,n):
 p=np.zeros(n+1,dtype=object);p[0]=c;return p
def rotation(q):
 a,b,c,d=q
 u,v,w,t=[mul(x,x) for x in q]
 z=cp(const(B*B,2*degree)-u-v-w-t)
 ab,ac,ad,bc,bd,cd=[2*mul(x,y) for x,y in [(a,b),(a,c),(a,d),(b,c),(b,d),(c,d)]]
 return z,arr([[u+v-w-t,bc-ad,bd+ac],[bc+ad,u-v+w-t,cd-ab],[bd-ac,cd+ab,u-v-w+t]])
def features(data):
 rows=arr(data)
 assert rows.shape==(56,degree+1) and all(type(v)==int for v in rows.flat)
 F=np.zeros((10,16,2*degree+1),dtype=object)
 count=0
 for i,j in enumerate((0,1,5,6)):
  k,A=rotation(rows[8*i:8*i+4]);l,C=rotation(rows[8*i+4:8*i+8])
  count+=k+l
  C=C[[1,0,2]][:,[1,0,2]]
  F[j,1:4]=A[:,2]+C[:,2]
  F[j,4:]=2*np.concatenate([A[:,0],C[:,1],C[:,0],A[:,1]])
 for i,j in enumerate((2,3,4,7,8,9)):
  s,v,y,h=rows[32+4*i:36+4*i]
  for e in (-1,1):
   t=const(B,degree)+e*y;u=s+e*v
   count+=cp(t)+cp(mul(t,t)-mul(u,u)-mul(h,h))
  J=F[j,:,:degree+1]
  J[0]=2*B*h;J[3]=2*B*y;J[4]=J[8]=2*B*s;J[10]=J[14]=2*B*v
 return F,count
def root(x):return arr([2*x[1],x[0]])
def pairing(u,v):
 return arr([u[0]@v[0].T+2*(u[1]@v[1].T),u[1]@v[0].T+u[0]@v[1].T])
def frame(i,F):
 p=arr([P[i+1],P[i]-P[i+1]])
 r=mul(p,p);g=const(M*M,2)
 den=g+3*r,-2*r
 def lift(a,b):return arr([bern(a,n),bern(b,n)])[:,:,None]
 ang=[lift(*den),lift(g-3*r,2*r),lift(-2*M*p,2*M*p)]
 # real and radical parts, Bernstein coefficient index, row, feature
 Y=arr([[bern(mul(v,t),n) for t in F.reshape(-1,2*degree+1)] for v in den]).transpose(0,2,1).reshape(2,n+1,10,16)
 L=Y*arr(W+W)[None,None,:,None]
 R=Y[:,:,[5,6,7,8,9,0,1,2,3,4],:]
 # Apply 8 O and 8 Gamma on the left.
 A=np.empty_like(L)
 A[:,:,:,0]=8*L[:,:,:,0]
 def hadamard(k,m):
  a,b,c=np.moveaxis(L[:,:,:,k:k+3],-1,0)
  return arr([m*root(a+b),m*root(a-b),2*m*c]).transpose(1,2,3,0)
 A[:,:,:,1:4]=hadamard(1,4)
 for j in (4,10):
  a=hadamard(j,1);b=hadamard(j+3,1)
  A[:,:,:,j:j+3]=a+b;A[:,:,:,j+3:j+6]=a-b
 def packs(X):
  return [X[:,:,:,a:b].reshape(2,n+1,-1) for a,b in ((0,1),(1,4),(4,10),(10,16))]
 return ang,packs(A),packs(R)
def blocks(i,j):
 (p,a,b),L,_=frames[i];(q,c,s),_,R=frames[j]
 if cap is None:
  r,t=k.numerator,k.denominator
  def k8(F):return 8*r*F
 else:
  t=2*cap.denominator
  def k8(F):return 2*t*(F+root(F))+(cap.denominator-cap.numerator)*root(F)
 scale=8*(2*sum(W))*(2*B*B)**2
 den=pairing(p,q)
 def tr(u,v):return t*pairing(L[u],R[v])
 H=scale*(k8(root(den))-3*t*den)+tr(0,0)
 Y=tr(1,1)
 Z=tr(2,2)-scale*k8(pairing(a,c))
 D=tr(3,3)-scale*k8(pairing(b,s))
 X=tr(3,2)-scale*k8(pairing(b,c))
 G=tr(2,3)-scale*k8(pairing(a,s))
 for e in (1,-1):yield e,arr([H+e*Y,Z+e*D,X+e*G])
def pos(x,y):
 if x>=0:return y>=0 or x*x>=2*y*y
 return y>=0 and 2*y*y>=x*x
def cone(h,f,z,k,x,d):
 return pos(h,f) and pos(h*h+2*f*f-z*z-2*k*k-x*x-2*d*d,2*(h*f-z*k-x*d))
def prove(C,depth=0):
 bad=False
 for j,u in enumerate(zip(*(row.flat for row in C.reshape(6,n+1,n+1)))):
  if not cone(*u):
   if j!=n+2:break
   bad=True
 else:
  if not bad:return 1,depth,0
  if all(cone(*(2*C[:,:,i,j]+C[:,:,1,1]).flat) for i,j in [(0,2),(2,0)]):
   return 1,depth,1
 assert depth<42,('inconclusive',depth)
 if depth%2:sons=[C@a.T for a in split(n)]
 else:sons=[a@C for a in split(n)]
 u,v=[prove(S,depth+1) for S in sons]
 return u[0]+v[0],max(u[1],v[1]),u[2]+v[2]
def verify(pair):
 i,j=pair;out=[]
 for e,C in blocks(i,j):
  try:
   if cap is not None and (i,j)==(0,0):
    from corner import triangle
    out.append(triangle(C))
   else:out.append(prove(C))
  except AssertionError:print('FAILED',i,j,e,flush=True);raise
 return out
M=10**6
def init(path,verbose=True):
 global B,P,W,k,degree,n,frames,cap
 with open(path) as f:d=json.load(f)
 B,P,W=d['B'],d['P'],d['W']
 cap=Fr(d['cap']) if 'cap' in d else None
 if cap is not None:assert 0<=cap<=1
 k=Fr(d['k']) if cap is None else 1
 assert all(type(u)==int for u in P+W+[B]) and P[0]==0 and P[-1]==M
 assert all(j>i for i,j in zip(P,P[1:])) and min(W)>0 and len(W)==5 and k>0 and B>0
 assert len(P)==len(d['rows'])+1
 degree=len(d['rows'][0][0])-1;n=2*degree+2
 frames=[];pieces=0
 for i,rows in enumerate(d['rows']):
  try:F,c=features(rows)
  except AssertionError:print('failed CP patch',i);raise
  budget=cap if cap is not None else Fr(3435036,10000000)
  if budget is not None:
   coeff=const(2*sum(W)*budget.numerator*(2*B*B)**2,4*degree)
   for weight,h in zip(W+W,F[:,0]):coeff-=budget.denominator*weight*mul(h,h)
   try:cp(coeff)
   except AssertionError:print('Budget fails',i);raise
  pieces+=c;frames.append(frame(i,F))
 if verbose:print('squared shift cap',budget,'passed on every interval')
 if verbose:print('degree',degree,'CP passed:',32*len(frames),'polynomials;',pieces,'leaves',flush=True)
if __name__=='__main__':
 path=sys.argv[1] if len(sys.argv)>1 else 'proof.json'
 threads=int(sys.argv[2]) if len(sys.argv)>2 else 1
 start=time.time();init(path)
 count=deep=corner=0;m=len(frames)
 jobs=[(i,j) for i in range(m) for j in range(i,m)]
 if threads>1:
  pool=multi.get_context('fork').Pool(threads)
  it=pool.imap_unordered(verify,jobs)
 else:it=map(verify,jobs)
 for z,out in enumerate(it,1):
  for c,d,b in out:
   count+=c;deep=max(deep,d);corner+=b
  if z%20==0:print(z,'pairs',count,'leaves depth',deep,'special',corner,'elapsed',round(time.time()-start,1),flush=True)
 if threads>1:pool.close();pool.join()
 assert z==len(jobs)
 if cap is not None:
  print('PASS: cap',cap,2*z,'blocks;',count,'leaves; depth',deep,'special',corner)
  sys.exit(0)
 print('PASS:',2*z,'blocks;',count,'leaves; depth',deep,'special',corner,'slope',k)
 upper=2*Fr(isqrt(2*10**60)+1,10**30)-1/(2*k)
 print('strict upper ceil x1e14',-(-upper*10**14//1))
