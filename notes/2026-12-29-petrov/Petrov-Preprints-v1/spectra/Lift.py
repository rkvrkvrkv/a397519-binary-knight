"""Connected simple covers, explicit colouring at multiplier one."""
from collections import Counter,defaultdict
import json
assert __debug__
def check(M):
 d=sum(M[:3]);D=sum(M[::3]);assert D%2 and d<=D
 name=[0]*3
 pairs=set();seen=set();times=defaultdict(list)
 g=defaultdict(set)
 for i in range(7):
  r=0
  for j in range(3):
   for e in range(M[3*i+j]):
    for t in range(D):
     u=i,(t-r)%D;v=j+7,(t+name[j])%D
     assert (u,v)not in pairs
     pairs.add((u,v))
     g[u].add(v);g[v].add(u)
     for x in (u,v):
      assert (x,t) not in seen;seen.add((x,t));times[x].append(t)
    name[j]+=1;r+=1
  assert r==d
 assert name==[D]*3
 for (i,c),T in times.items():
  assert len(T)==(d if i<7 else D)
  assert sorted(T)==sorted((c+r)%D for r in range(len(T)))
 todo=[(0,0)];hit=set(todo)
 while todo:
  u=todo.pop()
  for v in g[u]-hit:hit.add(v);todo.append(v)
 assert len(hit)==len(times)==10*D
 print(len(hit),'vertices',len(pairs),'simple edges',D,'slots')
if __name__=='__main__':
 for j in [0,1]:
  k,M,_=json.load(open('min%d.json'%j));check(M)
