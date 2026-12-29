"""Fixed-state periods and unconstrained schedules. Standard library."""
from Certificate import *
from math import gcd
from collections import Counter
def cyclic_order(S):
 def rec(l,todo):
  if not todo:return l
  for x in sorted(todo):
   # each arc has at most one start and one end
   ll=l+[x]
   if all(sum((i in S[z])!=(i in S[w]) for z,w in zip(ll+[0],[*ll[1:],0]))<=2 for i in range(10)):
    r=rec(ll,todo-{x})
    if r:return r
 return rec([0],set(range(1,len(S))))
def alternative(m):
 for o in permutations(range(1,7)):
  p=(0,)+o
  def rec(t,M):
   if t==7:return []
   for a in permutations([p[t],p[t-1],p[t-2]]):
    ids=[3*i+j for j,i in enumerate(a)]
    if not all(M[k] for k in ids):continue
    W=M.copy()
    for k in ids:W[k]-=1
    r=rec(t+1,W)
    if r is not None:return [(''.join(str(i+1)for i in a),1)]+r
  r=rec(0,m)
  if r is not None:return r
def tested(j):
 C,q,M,y,z,proof=load('period%d'%j);assert C==j
 S=load('choles')[j][0]
 O=cyclic_order(S)
 assert O and len(O)==len(S)and len(key(S))==len(set(map(tuple,S)))
 V=list(match(S));assert not dot(y,M)and gcd(q,dot(z,M))==1
 for a in V:
  assert dot(y,a)>=0
  if not dot(y,a):assert dot(z,a)%q==0
 schedule=[]
 for i in O:
  for a in match([S[i]]):
   w=['-']*3;idx=[i for i,x in enumerate(a) if x]
   for u in idx:w[u%3]=str(1+u//3)
   if proof.count(idx):schedule.append((''.join(w),proof.count(idx)))
 assert len(proof)==sum(t for w,t in schedule)
 X=runpy.run_path('Petrov-Parity.py')
 X['amounts'](schedule,[q*m for m in M],0,0)
 alt=alternative(M);assert alt
 X['amounts'](alt,M,0,0)
 print(j,'period',q,'fixed order',[S[i]for i in O], 'free witness',[w for w,n in alt])
def general(q):
 m=q+1
 Z=Counter()
 # First block omits both special and normal row 0, and a different column each time.
 for i in range(m):
  for t in range(m):
   for j in range(m):
    if i==0 and j==0:continue
    Z[j if j!=i else m,(j+t)%m]+=1
 assert set(Z.values())=={q}and len(Z)==m*(m+1)
if __name__=='__main__':
 for j in [1,10,37]:tested(j)
 for q in range(1,31):general(q)
 print('fixed template family tested through 30')
