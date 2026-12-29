"""A ten-vertex obstruction. Pure Python 3.10+, no solver or external data.
All lengths and bitsets are integers. Do not use python -O.
"""
from itertools import permutations, product, combinations
from functools import lru_cache
from collections import Counter
import sys
assert __debug__
ROWS=((33,0,0),)*2+((7,5,21),)+((1,32,0),)*2+((1,4,28),)*2
assert all(sum(row)==33 for row in ROWS)
assert [sum(q) for q in zip(*ROWS)]==[77]*3
def shapes(h):
 # Rows are indistinguishable here. Start the first walk at missing arc a.
 T=77+h
 if not h:
  yield (tuple(range(0,77,11)),0,0);return
 unique=set()
 for b,c in permutations(range(1,10),2):
  pos=0;segments=[[]]
  for i in range(10):
   if pos and pos%T==0:segments.append([])
   kind={0:'a',b:'b',c:'c'}.get(i,'R')
   segments[-1].append((kind,pos%T))
   pos+=33 if kind=='R' else h
  assert pos==3*T and 1<=len(segments)<=3
  for delta in product(range(T),repeat=len(segments)-1):
   rows=[];gaps={}
   for shift,walk in zip((0,)+delta,segments):
    for kind,u in walk:
     if kind=='R':rows.append((u+shift)%T)
     else:gaps[kind]=(u+shift)%T
   assert gaps['a']==0 and len(rows)==7
   shape=(tuple(sorted(rows)),gaps['b'],gaps['c'])
   if shape not in unique:
    unique.add(shape)
    yield shape
def check(h):
 n=h+77;mask=(1<<n)-1
 def arc(p,d):
  bits=((1<<d)-1)<<p
  return (bits&mask)|(bits>>n)
 R=[arc(p,33) for p in range(n)]
 H=[mask^arc(p,h)for p in range(n)]
 stage=[0]*5
 for rows,b,c in shapes(h):
  stage[0]+=1
  X=[R[j]for j in rows]
  # The two pure A rows are disjoint and are entirely on A.
  for u,v in combinations([i for i in range(7) if X[i]&~H[0]==0],2):
   if X[u]&X[v]:continue
   stage[1]+=1
   free=(H[0]^(X[u]|X[v]),H[b],H[c])
   left=[i for i in range(7)if i!=u and i!=v]
   usable=[sum(1<<j for j,i in enumerate(left)
               if all((X[i]&F).bit_count()>=z for F,z in zip(free,w)))
           for w in (ROWS[2],ROWS[3],ROWS[5])]
   M,B,C=usable
   if not M or B.bit_count()<2 or C.bit_count()<2 or (M|B|C)!=31:continue
   stage[2]+=1
   for m in range(5):
    if not (M>>m)&1:continue
    for i,j in combinations([t for t in range(5) if t!=m and B>>t&1],2):
     rest=[t for t in range(5) if t not in (m,i,j)]
     if not all(C>>t&1 for t in rest):continue
     stage[3]+=1
     order=[left[t]for t in (m,i,j,*rest)]
     # For each letter, each subset of the five mixed rows needs
     # enough distinct free slots in the union of its row arcs.
     for pattern in range(1,32):
      use=[z for z in range(5)if pattern>>z&1]
      union=0
      for z in use:union|=X[order[z]]
      if any(sum(ROWS[2+z][w] for z in use)>(union&free[w]).bit_count() for w in range(3)):break
     else:
      stage[4]+=1
      print('SURVIVOR',n,rows,b,c,u,v,order,flush=True)
 return stage
if __name__=='__main__':
 total=[0]*5
 for h in range(155):
  stats=check(h);total=[x+y for x,y in zip(total,stats)]
  print(h+77,*stats,flush=True)
 print('TOTAL',*total)
 assert total[-1]==0

