"""Standard library only. Check the necessity part of the 13-parameter result.
Run in this directory, Python 3.10+ without -O. Uses the 306 saved weights.
"""
from itertools import permutations
from fractions import Fraction
from direct import *
import sys
def load(file):
 return json.load(open(file+'.json'))
def dot(x,y):
 assert len(x)==len(y)
 return sum(a*b for a,b in zip(x,y))
def embed(t):
 k=t[0];m=sum(([a,b,3*k-a-b]for a,b in zip(t[1::2],t[2::2])),[])
 return m+[7*k-sum(m[j::3]) for j in range(3)]
def match(s):
 for t in s:
  for p in permutations(i-3 for i in t if i>=3):
   v=[0]*21
   for i,j in zip(p,[j for j in range(3)if j not in t]):v[3*i+j]=1
   yield v
def key(s):return tuple(sorted(tuple(sorted(t)) for t in s))
def check():
 X=runpy.run_path('Petrov-Parity.py')
 W=[sum(map(list,r),[])for r in X['weights']()]
 idx,dual,proof=load('duals')
 S=[load('compressed')[i]for i in idx]
 assert len(dual)==len(W)==306 and len(S)==26
 for j in range(13):
  x=[int(j==i)for i in range(13)];v=embed(x)
  # scores() takes checked matrices. Here evaluate the same linear forms on the coordinate vectors.
  k=x[0];_,p,r,_,P,R,_,_,_,b,_,q,B,_,Q,a,y,_,A,Y,_=v
  terms=[k-P-A-2*Y,k-p-A-2*Y,k-a-y-A-Y,k-2*(a+y),y-b-B-q-Q,Y-b-B-q-Q,a-p-r-P-R,A-p-r-P-R]+[d-p-P-h for d in (b,B) for h in (r,R)]+[d-b-B-c-h+g for d,c in ((y,A),(Y,a))for h in (q,Q)for g in (p,P)]
  if j==0:columns=[]
  columns.append(terms)
  for w,(d,z) in zip(W,dual):
   assert d>0 and all(0<=i<26 and h>0 for i,h in z)and any(i<20 for i,h in z)
   assert dot(w,v)*d==sum(S[i][j]*h for i,h in z)
 assert sorted(map(tuple,S[:20]))==sorted(zip(*columns))
 assert sorted(map(tuple,S[20:]))==sorted(zip(*[[embed([int(i==j)for i in range(13)])[l] for l in [1,2,4,5,11,14]] for j in range(13)]))
 print('20 strict forms and 6 coordinates imply all 306 inequalities')
 U=load('U');Z=load('restrict0')
 assert len(Z)==len(proof)==len(U)==56
 tables={key(s)for s in U}
 assert len(tables)==56
 masks=X['state_masks']()
 states=list(masks);pos={x:i for i,x in enumerate(states)}
 cases=sorted(set((s,int((n,h)==(2,1)))for n,h,s in X['shapes']()))
 sub=[([pos[w]for w in s],e)for s,e in cases]
 seen=set()
 for p in permutations(range(3,10)):
  g=(0,1,2)+p
  lab=[tuple(sorted(g[i]for i in t))for t in states]
  bad=[masks[t]for t in lab]
  for ids,e in sub:
   acc=-1
   for i in ids:
    acc&=bad[i]
    if not acc:break
   if not acc:
    assert e
    seen.add(key([lab[i]for i in ids]))
 assert seen==tables
 print('all',len(sub)*5040,'labelled cases checked, exactly',len(seen),'surviving sets')
 for s,(val,cert),pairs in zip(U,Z,proof):
  A=list(match(s))
  def data(a,k):
   return [sum(a[j::3])-7*k for j in range(3)]+[sum(a[j:j+3])-3*k for j in range(0,21,3)]
  if pairs is None:
   assert val=='0'
   w={i:Fraction(u,d)for i,u,d in cert}
   assert all((0<=i<327 and v>=0)or 328<=i<338 for i,v in w.items())
   assert sum(v for i,v in w.items()if i<306)>0
   for a,k in [(a,0)for a in A]+[([0]*21,1)]:
    z=data(a,k)
    assert sum(v*(dot(a,W[i])if i<306 else a[i-306]if i<327 else z[i-328])for i,v in w.items())<=0
  else:
   assert len(pairs)==2
   for h,(a,k)in enumerate([(a,0)for a in A]+[([0]*21,1)]):
    z=data(a,k)
    # Here we use the extension of each form obtained by eliminating the last row and the third column.
    y=[k]+[a[j]for j in range(18)if j%3!=2]
    targets=[2*(y[5]+y[6]+y[11]+y[12])-3*k,27*k-2*sum(y[1:])]
    for target,(d,parts) in zip(targets,pairs):
     assert d>0 and all(c>0 and 0<=i<21+len(A) for i,c in parts)
     assert target*d==sum(c*(z[i] if i<10 else -z[i-10]if i<20 else int(i-20==h)) for i,c in parts)
 print('24 contradictions, 32 pairs of necessary inequalities verified')
if __name__=='__main__':check()
