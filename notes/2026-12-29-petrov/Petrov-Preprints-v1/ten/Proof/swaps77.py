"""An explicit solution in disjoint swaps for eleven disjoint copies.
Only standard Python. Optional argument: CSV output path, indexed from zero.
"""
from collections import defaultdict, Counter
from itertools import product,combinations
import csv,sys
assert __debug__
ROWS=((33,0,0),)*2+((7,5,21),)+((1,32,0),)*2+((1,4,28),)*2
def layers(n,d,edges):
 D=defaultdict(list)
 for i,j,b in edges:D[i,j].append(b)
 assert len(edges)==n*d
 for _ in range(d):
  match={}
  def go(i,seen):
   for j in range(n):
    if j in seen or not D[i,j]:continue
    seen.add(j)
    if j not in match or go(match[j],seen):match[j]=i;return True
   return False
  for i in range(n):assert go(i,set())
  yield [(i,j,D[i,j].pop())for j,i in sorted(match.items())]
 assert not any(D.values())
def construction():
 orig={};cnt=Counter();edges=[]
 for i,row in enumerate(ROWS):
  j=0
  for c,v in enumerate(row):
   for dummy in range(v):
    orig[i,j]=c
    edges.append((i*3+j//11,c*7+cnt[c]//11,(i,j)))
    j+=1;cnt[c]+=1
 assert list(cnt.values())==[77]*3
 buckets=defaultdict(list)
 for q,L in enumerate(layers(21,11,edges)):
  E=[];ct=Counter()
  for i,j,b in L:
   c=orig[b]
   w=ct[c];ct[c]+=1
   E.append((b[0],2*c+w//3 if w<6 else 6,b))
  for Q in layers(7,3,E):
   dest=next(orig[b] for i,j,b in Q if j==6)
   for i,j,b in Q:buckets[q,orig[b],dest].append(b)
 for q,c,t in product(range(11),range(3),range(3)):
  assert len(buckets[q,c,t])==2+(c==t)
 def bundle(p,q,c,t):
  return [(7*p+i,j) for i,j in buckets[q,c,t]]
 moves=[]
 for p,q in combinations(range(11),2):
  for c,t in product(range(3),repeat=2):
   moves.extend(zip(bundle(p,q,c,t),bundle(q,p,t,c)))
 for p in range(11):
  for c,t in combinations(range(3),2):
   X=bundle(p,p,c,t);Y=bundle(p,p,t,c)
   if any(x[0]==y[0]for x,y in zip(X,Y)):Y.reverse()
   moves.extend(zip(X,Y))
 return moves
def check(moves):
 start={}
 for i in range(77):
  colors=[3*(i//7)+c for c,r in enumerate(ROWS[i%7])for _ in range(r)]
  for j,c in enumerate(colors):start[i,j]=c
 assert len(start)==2541 and Counter(start.values())==Counter({i:77 for i in range(33)})
 used=set();end=start.copy()
 for x,y in moves:
  assert x[0]!=y[0] and start[x]!=start[y] and x not in used and y not in used
  used.update((x,y));end[x],end[y]=start[y],start[x]
 assert len(moves)==1221 and len(end)-len(used)==99
 for i in range(77):assert sorted(end[i,j]for j in range(33))==list(range(33))
 print('PASS 77 owners, 33 colors, 2541 balls, 1221 swaps, 99 fixed')
 return start
if __name__=='__main__':
 moves=construction();colors=check(moves)
 if len(sys.argv)>1:
  with open(sys.argv[1],'w',newline='') as f:
   out=csv.writer(f);out.writerow(['owner_1','ball_1','color_1','owner_2','ball_2','color_2'])
   for x,y in moves:out.writerow([*x,colors[x],*y,colors[y]])

