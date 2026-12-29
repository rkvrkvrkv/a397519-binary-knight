"""Direct checks of the positive side of the parameterized example."""
from pathlib import Path
assert __debug__
for k in range(6,11):
 lines=Path(__file__).with_name(f'bound{k}.txt').read_text().split()
 key,h,*data=lines; T=7*k+int(h)
 assert T==[43,50,61,68,75][k-6]
 rows=[(3*k,0,0)]*2+[(k-4,k-6,k+10)]+[(1,3*k-1,0)]*2+[(1,4,3*k-5)]*2
 assert len(data)==14
 slot=[set() for _ in range(T)]
 for v,pos,word in zip(rows,data[::2],data[1::2]):
  assert len(word)==3*k and tuple(word.count(a)for a in 'ABC')==v
  for offset,c in enumerate(word):
   t=(int(pos)+offset)%T
   assert c not in slot[t]
   slot[t].add(c)
 for a in 'ABC':
  assert sum(a in x for x in slot)==7*k
  assert sum(a in x and a not in slot[j-1]for j,x in enumerate(slot))==1
 print('PASS',k,T)

