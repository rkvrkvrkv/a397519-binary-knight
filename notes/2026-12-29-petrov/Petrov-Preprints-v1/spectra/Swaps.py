"""One round of ball swaps for arbitrary square arrays of rectangular
components when p=a q + eps and |eps|<=2. No dependencies."""
from collections import defaultdict, Counter
from itertools import product,combinations
import random,json
assert __debug__
def factors(n,d,E):
 T=defaultdict(list)
 for i,j,b in E:T[i,j].append(b)
 assert len(E)==n*d
 for _ in range(d):
  match={}
  def go(i,seen):
   for j in range(n):
    if j in seen or not T[i,j]:continue
    seen.add(j)
    if j not in match or go(match[j],seen):match[j]=i;return True
   return False
  for i in range(n):assert go(i,set())
  yield [(i,j,T[i,j].pop())for j,i in sorted(match.items())]
 assert not any(T.values())
def decompose(M,h,r):
 p=len(M);q=len(M[0]);E=[];cnt=Counter()
 for i,l in enumerate(M):
  assert len(l)==q and sum(l)==q*h and min(l)>=0
  j=0
  for c,v in enumerate(l):
   for t in range(v):
    E.append((i*q+j//h,c*p+cnt[c]//h,(r,i,c,t)))
    j+=1;cnt[c]+=1
 assert all(cnt[c]==p*h for c in range(q))
 for L in factors(p*q,h,E):yield [(u//q,b[2],b)for u,v,b in L]
def residual(E,p,q,a,e):
 # q-regular completion. Ports have only one end subject to a label constraint.
 r=abs(e);k=Counter();edges={};ports=[]
 for i,c,b in E:
  j=k[c];k[c]+=1
  if e>=0 and j>=a*q:
   z=j-a*q;edges[b]=(i,a*q+z,True);ports.append(b)
  else:edges[b]=(i,c*a+j//q,False)
 if e<0:
  for c,z in product(range(q),range(r)):
   b=(-1,z,c,0)
   edges[b]=(p+z,c*a+a-1,True);ports.append(b)
 n=max(p,a*q)
 lab={b:t for t,L in enumerate(factors(n,q,[(u,v,b)for b,(u,v,o)in edges.items()]))for i,j,b in L}
 def check():
  for side in (0,1):
   seen=Counter((uv[side],lab[b])for b,uv in edges.items()if not(uv[2]and side==(1 if e>0 else 0)))
   assert max(seen.values(),default=1)==1 and len(seen)==q*(p if side==0 else a*q)
  assert Counter(lab[b]for b in ports)==Counter({i:r for i in range(q)})
 def components():
  seen=set();C=[]
  for b in ports:
   if b in seen:continue
   D={b};stack=[b]
   while stack:
    c=stack.pop()
    for w in ports:
     if w not in D and (w[2]==c[2]or lab[w]==lab[c]):
      D.add(w);stack.append(w)
   seen.update(D);C.append(sorted(D))
  return C
 check();steps=0
 if r==2:
  while len(C:=components())>1:
   u,v=C[0][0],C[1][0];colors={lab[u],lab[v]}
   adj=defaultdict(list)
   for b,(i,j,o)in edges.items():
    if lab[b]not in colors:continue
    if not(o and e<0):adj[0,i].append(b)
    if not(o and e>0):adj[1,j].append(b)
   mates=defaultdict(list)
   for x,y in adj.values():mates[x].append(y);mates[y].append(x)
   z=u;path=[u];prev=None
   while True:
    J=[x for x in mates[z]if x!=prev]
    if not J:break
    assert len(set(J))==1
    prev,z=z,J[0];path.append(z)
   assert z in C[1] and lab[z]==lab[v] and len(path)%2==0
   for b in path:lab[b]=sum(colors)-lab[b]
   check();steps+=1
   assert len(components())==len(C)-1
 # Use the same symmetric residual pattern for every call. For a cycle,
 # its row and label vertices may independently be renamed.
 colmap={};dmap={}
 if r==2:
  c=0;last=None
  for i in range(q):
   assert c not in colmap
   colmap[c]=i
   t=next(lab[b]for b in ports if b[2]==c and lab[b]!=last)
   assert t not in dmap;dmap[t]=(-i)%q
   c=next(b[2]for b in ports if lab[b]==t and b[2]!=c)
   last=t
  assert c==0
 elif r==1:
  colmap={i:i for i in range(q)};dmap={lab[b]:b[2]for b in ports}
 else:colmap=dmap={i:i for i in range(q)}
 rev={i:c for c,i in colmap.items()}
 Z=defaultdict(list)
 for i,c,b in E:Z[colmap[c],dmap[lab[b]]].append(b)
 for i,j in product(range(q),repeat=2):
  assert len(Z[i,j])==a+(1 if e>0 else -1)*int(((i+j)%q<2 if r==2 else i==j)and r>0)
 return Z,rev,steps
def construct(blocks,a,e):
 h=len(blocks);p=len(blocks[0]);q=len(blocks[0][0])
 assert q>=2 and abs(e)<=2 and a*q+e==p and p>0
 pairs=[];P={};steps=0
 for i,M in enumerate(blocks):
  assert len(M)==p
  for j,E in enumerate(decompose(M,h,i)):
   Z,R,n=residual(E,p,q,a,e)
   P[i,j]=Z,R;steps+=n
 def pick(i,j,x,y):return P[i,j][0][x,y]
 # Row types in the reverse bundle must agree with the desired new
 # colours. For an internal bundle the reflection uses the same naming.
 for i in range(h):
  for j in range(i,h):
   for x,y in product(range(q),repeat=2):
    if i==j and x>=y:continue
    for b,c in zip(pick(i,j,x,y),pick(j,i,y,x)):
     if b[:2]!=c[:2]:pairs.append((b,c))
 return pairs,steps
def verify(blocks,pairs):
 h=len(blocks);p=len(blocks[0]);q=len(blocks[0][0])
 initial={(g,i,c,t):(g,c)for g,M in enumerate(blocks)for i,l in enumerate(M)for c,v in enumerate(l)for t in range(v)}
 assert len(initial)==p*q*h*h
 end=initial.copy();seen=set()
 for b,c in pairs:
  assert b[:2]!=c[:2] and b not in seen and c not in seen
  seen.update((b,c));end[b],end[c]=initial[c],initial[b]
 assert len({(b[:2],v)for b,v in end.items()})==p*q*h*h
 return len(initial),len(pairs),len(initial)-2*len(pairs)
def random_data(p,q,h,g):
 X=[]
 for i in range(h):
  w=list(range(q))*(p*h);g.shuffle(w);L=[]
  for j in range(p):
   t=Counter(w[j*q*h:(j+1)*q*h]);L.append([t[c]for c in range(q)])
  X.append(L)
 return X
if __name__=='__main__':
 k,M,_=json.load(open('min0.json'))
 A=[M[i:i+3]for i in range(0,21,3)]
 moves,steps=construct([A]*k,2,1)
 print('17 copies',verify([A]*k,moves))
 if '--build' in __import__('sys').argv:json.dump(moves,open('Swaps119.json','w'))
 else:assert verify([A]*k,[(tuple(a),tuple(b))for a,b in json.load(open('Swaps119.json'))])==verify([A]*k,moves)
 g=random.Random(741115);n=steps=0
 for q,e,a,h in product((3,4,5,7,9,13),(-2,-1,0,1,2),[1,2],[2,3,5]):
  B=random_data(a*q+e,q,h,g);moves,r=construct(B,a,e)
  verify(B,moves);steps+=r;n+=1
 print('all random tests passed',n,'cycle mergers',steps)
