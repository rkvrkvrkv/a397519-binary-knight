"""Recompute the finite cover for the doubling theorem. No web/API calls."""
from cover import *
import functools,itertools,sys
from fractions import Fraction
from math import gcd
assert __debug__
Ys=functools.lru_cache(None)(Ys)
def read(fn):return json.load(open(fn+'.json'))
def restrict(V,u):
 h=[sum(a*b for a,b in zip(u,x)) for x in V]
 if min(h)>=0:return V
 if max(h)<=0:return [x for x,t in zip(V,h)if t==0]
 A=[x for x,t in zip(V,h)if t>=0]
 for x,a in zip(V,h):
  if a<=0:continue
  for y,b in zip(V,h):
   if b>=0:continue
   v=[a*q-b*p for p,q in zip(x,y)]
   d=gcd(*v);A.append([t//d for t in v])
 return nm.Cone(cone=[list(x)for x in sorted(set(map(tuple,A)))]).ExtremeRays()
def verify(V,node,stats):
 j,p,others=node
 assert 0<=j<100 and j not in (1,10,37)and 0<=p<len(perm)
 stats[j]+=1
 W=V
 for u,child in others:
  if not W:break
  assert len(u)==21 and all(type(x)==int for x in u)
  V1=restrict(W,[-x for x in u])
  if V1:verify(V1,child,stats)
  if W:W=restrict(W,u)
 if W:
  F=Ys(j)
  assert len(W[0])==21 and int(np.max(abs(F)))*max(map(max,W))*21<2**62
  assert np.min(F.astype(np.int64)@np.array(W,dtype=np.int64)[:,perm[p]].T)>=0
def checkter():
 U,ex=dataset(1)
 for j in (0,1):assert np.array_equal(np.array(U if j==1 else dataset(0)[0]).sum(0)>0,np.ones(21,dtype=bool))
 Y=Ys(0);A=np.array(U)[:,perm[4650]]@Y.T;Q=np.array([margin(x)for x in U])
 sol={i:(d,c)for i,d,c in read('dom')}
 for i,y in enumerate(A.T):
  if min(y)>=0:continue
  d,c=sol[i];assert d>0 and max(d,*map(abs,c))<10000 and min(y*d+Q@c)>=0
 print('class 1 contained in class 0, checked via',len(sol),'certificates',flush=True)
def check():
 checkter()
 P=read('products');F=read('four')
 for j in (10,37):
  U,ex=dataset(j)
  bad={i for i,(k,t)in enumerate(P[str(j)]) if k>2}
  assert {i for i,g,p in F[str(j)]}==bad
  def emit(z,V):
   assert all(0<=idx<len(U)for idx in z)
   assert [sum(U[idx][i]for idx in z)for i in range(21)]==[sum(v[i]for v in V)for i in range(21)]
  for i,good,pairs in F[str(j)]:
   h=ex[i]
   for t,z in good:emit(z,[h,h,U[t]])
   for l,z in pairs:emit(z,[h,h,ex[l],ex[l]])
   for l in bad:
    if l not in dict(pairs):
     assert not(set(P[str(j)][l][1])&set(dict(good)))
     k,z=P[str(j)][l];assert k==4
     emit(z,[ex[l]]*4)
   B=[g for t,g in enumerate(U)if t not in dict(good)]
   assert len(B)<=18
   E=np.array([margin(x)for x in B]).T
   rays=nm.Cone(equations=E.tolist()).ExtremeRays()
   V=[]
   for r in rays:
    assert min(r)>=0
    v=[sum(x*y for x,y in zip(r,c))for c in zip(*B)]
    assert not any(margin(v))
    V.append([x//gcd(*v)for x in v])
   V=nm.Cone(cone=V).ExtremeRays()
   w=71 if len(V)==72 else 28
   if 'sol'+str(w)not in cache:
    cache['sol'+str(w)]=read('slices/sol10_'+str(w))
   W=read('slices/f10_'+str(w))[1]
   assert any(sorted(map(tuple,np.array(V)[:,perm[t]]))==sorted(map(tuple,W))for t in [0,1])
   print('reduced',j,i,len(B),len(V),flush=True)
 for w in [28,71]:
  cnt=Counter()
  verify(read('slices/f10_'+str(w))[1],cache['sol'+str(w)],cnt)
  print('covered',w,sum(cnt.values()),cnt,flush=True)
cache={}
if __name__=='__main__':check()
