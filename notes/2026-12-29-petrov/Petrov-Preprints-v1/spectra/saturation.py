"""Recompute the finite Hilbert basis calculation with PyNormaliz 2.24.
Use python3 without -O and with numpy and scipy. No cloud requests."""
from margins import *
from importlib import import_module
from Cloud.index import proof
from collections import Counter
import sys
def verify(create=False):
 canon=import_module('class').canon
 cases=list(X['shapes']())
 keys=set(canon(s)for n,h,s in cases)
 assert len(cases)==3710 and len(keys)==len(L)==100
 assert keys==set(canon(s)for s,*_ in L)
 from pathlib import Path
 saved={}if create else json.load(open('products.json'))
 num=Counter();tt=Counter()
 for j,(s,n,h,a,b,c,d,ex)in enumerate(L):
  u,h=dataset(j)
  assert len(u)==a and h==ex
  aa,bb,cc,dd,hh=analyze(s)
  assert (aa,bb,cc,dd)==(a,b,c,d) and sorted(hh)==sorted(ex)
  m=6 if j==1 else 4 if j in (10,37)else 2
  tt[m]+=1
  if not h:continue
  if create:saved[str(j)]=[]
  for i,t in enumerate(h):
   if create:
    for k in (2,3,4):
     if m%k:continue
     z=proof(u,t,k)
     if z is not None:break
    assert z is not None
    ids=[u.index(tuple(int(w in f)for w in range(21)))for f in z]
    saved[str(j)].append([k,ids])
   k,ids=saved[str(j)][i]
   assert 0<k<=4 and m%k==0
   assert all(0<=idx<len(u) for idx in ids)
   assert [sum(u[a][i]for a in ids)for i in range(21)]==[k*x for x in t]
   num[k]+=1
  print('class',j,'extra',len(h),flush=True)
 if create:json.dump(saved,open('products.json','w'))
 print(tt,num)
 assert tt=={2:97,4:2,6:1}and num=={2:1497,3:20,4:11}
if __name__=='__main__':verify('--build' in sys.argv)
