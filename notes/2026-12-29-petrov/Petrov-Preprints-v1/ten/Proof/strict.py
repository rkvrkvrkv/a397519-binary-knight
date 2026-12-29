"""Piecewise-linear feasibility over 0<t<1/10 and continuous circumference.
Normalize by k/2, so every row has length 6 and T=14+H.
Works entirely with integer arithmetic in homogeneous barycentric coordinates.
"""
from itertools import permutations,product,combinations
from math import gcd
from collections import Counter
import sys
assert __debug__
# row demands r + s*t in units k/2
D=[[ (2,-8),(2,-12),(2,20) ], [(0,2),(6,-2),(0,0)],[(0,2),(6,-2),(0,0)],[(0,2),(0,8),(6,-10)],[(0,2),(0,8),(6,-10)]]
subsets=[]
for l in (1,2,3,4,5):
 for part in combinations(range(5),l):
  subsets.append((part,[(sum(D[i][j][0]for i in part),sum(D[i][j][1]for i in part)) for j in range(3)]))
def dot(p,a):return sum(u*v for u,v in zip(p,a))
def clip(P,a):
 out=[]
 for i,p in enumerate(P):
  q=P[i-1];x=dot(q,a);y=dot(p,a)
  if x*y<0:
   v=[abs(y)*j+abs(x)*k for j,k in zip(q,p)]
   d=gcd(*v);out.append(tuple(i//d for i in v))
  if y>=0:out.append(p)
 return list(dict.fromkeys(out))
def exists(n,A):
 # System w_i >=0, sum w_i=1, 0<t<1/10, sum w_i*a_i >= b*t.
 U=[((1,)*n,10)];L=[];P=[tuple(int(i==j)for i in range(n)) for j in range(n)]
 for a,b in A:
  if b>0:
   if max(a)<=0:return False
   U.append((a,b))
  elif b<0:L.append((tuple(-i for i in a),-b))
  elif min(a)<0:
   P=clip(P,a)
   if not P:return False
 for u,b in U:
  for v,c in L:
   y=tuple(c*i-b*j for i,j in zip(u,v))
   if min(y)<0:
    P=clip(P,y)
    if not P:return False
 for u,b in U:
  if min(u)<0:
   P=clip(P,u)
   if not P:return False
 return all(any(dot(p,u)>0 for p in P) for u,b in U) and all(any(10*dot(p,v)<c*sum(p) for p in P)for v,c in L)
def words():
 for b,c in permutations(range(1,10),2):
  yield ''.join('a' if i==0 else 'b' if i==b else 'c' if i==c else 'R' for i in range(10))
def pieces(w,h):
 z=0;walks=[];T=14+h
 for i,r in enumerate(w):
  if i==0 or (h>0 and z%T==0):walks.append([])
  walks[-1].append((r,z%T))
  z+=6 if r=='R' else h
 assert z==3*T and len(walks)<=3
 return walks
def geom(walks,h,shifts=()):
 T=14+h;mask=(1<<T)-1;X=[];U={}
 for j,Q in enumerate(walks):
  for r,b in Q:
   x=(b+(shifts[j-1] if j and j<=len(shifts) else 0))%T
   y=((1<<(6 if r=='R'else h))-1)<<x
   y=(y&mask)|(y>>T)
   if r=='R':X.append(y)
   else:U[r]=mask^y
 return (X,[U[c]for c in 'abc'])
def domains():
 # Every proper subword closing up has winding 1 or a winding-1 complement.
 B={0,28}
 for l in range(8):
  for j in (0,2,3):
   a=6*l-14;b=1-j
   if a%b==0 and 0<a//b<=28:B.add(a//b)
 B=sorted(B);print('grid',B,flush=True)
 for w in words():
  for a,b in zip(B,B[1:]):
   yield ('one',a,b,w),[geom(pieces(w,h),h)for h in (a,b)]
  for h in B[1:]:
   W=pieces(w,h);T=14+h
   if len(W)==1:continue
   d=gcd(6,h,T)
   if len(W)==2:
    for s in range(0,T,d):
     yield ('two',h,s,w),[geom(W,h,(i,))for i in (s,s+d)]
   if len(W)==3:
    for s,t in product(range(0,T,d),repeat=2):
     for i,j in [(d,0),(0,d)]:
      yield ('three',h,s,t,i,j,w),[geom(W,h,(a,b))for a,b in [(s,t),(s+i,t+j),(s+d,t+d)]]
pairs=list(combinations(range(7),2))
def test(V):
 n=len(V)
 for i,j in pairs:
  G=[(X,(U[0]&~(X[i]|X[j]),U[1],U[2]))for X,U in V]
  eq=tuple(2-u[0].bit_count()for x,u in G)
  if max(eq)<0:continue
  # The pure A constraint has nonpositive slack. It forces a face.
  G=[g for g,v in zip(G,eq) if not v]
  n=len(G)
  left=[t for t in range(7) if t!=i and t!=j]
  ok={}
  for k in (0,1,3):
   ok[k]={t for t in left if all(max((x[t]&u[c]).bit_count()for x,u in G)*10>=10*r+min(s,0)+int(s>0) for c,(r,s) in enumerate(D[k]))}
  if not ok[0] or len(ok[1])<2 or len(ok[3])<2:continue
  for m in sorted(ok[0]):
   for B in combinations(sorted(ok[1]-{m}),2):
    C=[t for t in left if t!=m and t not in B]
    if not set(C)<=ok[3]:continue
    order=(m,*B,*C)
    A=[]
    for part,req in subsets:
     choices=[]
     for x,u in G:
      mask=0
      for pos in part:mask|=x[order[pos]]
      choices.append([(mask&w).bit_count()for w in u])
     for c,(r,s) in enumerate(req):
      p=tuple(v[c]-r for v in choices)
      if max(p)*10<min(0,s)+int(s>0):break
      if min(p)*10<max(0,s):A.append((p,s))
     else:continue
     break
    else:
     if exists(n,A):return (i,j,order,G,A)
if __name__=='__main__':
 stats=Counter()
 for name,V in domains():
  stats[name[0]]+=1
  ans=test(V)
  if ans:
   print('CANDIDATE',name,ans,flush=True)
   sys.exit(1)
 print('PASS',stats)

