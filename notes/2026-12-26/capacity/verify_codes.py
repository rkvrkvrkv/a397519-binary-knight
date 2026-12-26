"""Exact verifier. Python 3.10+ standard library with assertions enabled.
All comparisons in the mathematical certificate are integer comparisons.
A row bit equal to 1 represents a displayed zero. No scipy dependency.
"""
import json,sys
from pathlib import Path
if not __debug__:raise SystemExit('Please run Python without -O')
def parse(data):
 return {tuple(int(j) for j in k.split(',')):v for k,v in data.items()}
def enumerate_rectangles(w,m):
 def gen(r):
  if len(r)==m:
   yield r
   return
  u=r[-1] if r else 0
  v=r[-2] if len(r)>1 else 0
  blocked=(u<<2)|(u>>2)|(v<<1)|(v>>1)
  mask=((1<<w)-1)&~blocked
  t=mask
  while True:
   yield from gen(r+(t,))
   if t==0:break
   t=(t-1)&mask
 return gen(())
def check_cost(p,M,D,l):
 # floor rounding gives a rigorous lower bound for (p/M)^D in fixed point.
 n=D; big=l+96; one=1<<big; y=one; b=(p<<big)//M
 while n:
  if n&1:y=(y*b)>>big
  n>>=1
  if n:b=(b*b)>>big
 if y<<l >= one:return True
 return p**D<<l >= M**D
def verify(src):
 d=json.loads(Path(src).read_text())
 w,m,A,C,s,B,D,M=d['w'],d['m'],d['A'],d['C'],d['which'],d['B'],d['D'],d['M']
 P,Q=d['P'],d['Q']
 def key(r):return ','.join(map(str,r))
 assert min(B,D,M)>0 and w>=3 and m>=3
 for v in [w,m,B,D,M,*A,*s,]:assert type(v) is int
 assert all(type(v) is int for table in (P,Q) for v in table.values())
 assert len(A)==m and min(A)>0 and len(s)==m and all(0<=i<len(C) for i in s)
 if d['kind']=='triples':
  assert m==3 and sum(A)==B and not Q
 else:
  assert d['kind']=='block' and A==[B]*m and s==[0]*m
 rhs=M**D
 for tab in C:
  assert len(tab)==1<<w
  for i in range(0,len(tab),2):
   assert tab[i][1]+tab[i+1][1]==M
  for l,p in tab:
   assert type(l) is int and l>=0 and type(p) is int and 0<p<M
   assert check_cost(p,M,D,l)
 def vert(r):
  if not Q or r==r[::-1]:return 0
  if r>r[::-1]:return -Q[key(r[::-1])]
  return Q[key(r)]
 def hor(r):return P[key(min(r,r[::-1]))]
 top=-10**100;cnt=0
 for r in enumerate_rectangles(w,m):
  cnt+=1
  left=tuple(x>>1 for x in r)
  right=tuple(x%(1<<(w-1)) for x in r)
  z=sum(A[j]*C[s[j]][x][0] for j,x in enumerate(r))
  val=z+hor(left)-hor(right)+vert(r[:-1])-vert(r[1:])
  top=max(top,val)
 den=sum(A)*D
 print(Path(src).name, 'windows',cnt,'max',top,'denominator',den,'exponent <=', (top*1000000+den-1)//den, '/ 1000000')
 print('horizontal potential span',max(P.values())-min(P.values()),'vertical max abs',max(map(abs,Q.values()),default=0),'scale',B*D)
 if 'target' in d:
  num,denTarget=d['target']
  assert type(num) is int and type(denTarget) is int and 0<num<denTarget
  assert top*denTarget<=num*den
  print('certified exponent',num,'/',denTarget)
if __name__=='__main__':
 for src in sys.argv[1:] or ["block.json"]:verify(src)
