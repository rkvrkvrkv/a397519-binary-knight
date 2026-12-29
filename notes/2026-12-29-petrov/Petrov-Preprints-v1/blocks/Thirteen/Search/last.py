import subprocess as sp,sys
from pysat.solvers import Solver
from pathlib import Path
p=sp.Popen(['./fgs','13','4','11','4','5000','2000000000'],stdin=sp.PIPE,stdout=sp.PIPE,text=True,bufsize=1)
p.stdin.write(Path('last.txt').read_text().strip()+'\n')
s=Solver(name='cadical195')
def bits(m):
 while m:
  x=m&-m;yield x.bit_length()-1;m^=x
def choice(i,b):return i*32+b+1
nxt=4000
events={}
def event(i,mask):
 global nxt
 if (i,mask) not in events:
  nxt+=1
  for x in bits(mask):
   s.add_clause([-choice(i,x),nxt])
  events[i,mask]=nxt
 return events[i,mask]
while True:
 line=p.stdout.readline()
 if line.startswith("DOM"):
  dom=list(map(int,line.split()[1:]))
  for i,m in enumerate(dom):
   s.add_clause([choice(i,x)for x in bits(m)])
   for x in bits(m):
    for y in bits(m):
     if x<y:s.add_clause([-choice(i,x),-choice(i,y)])
 elif line.startswith("GO"):
  if not s.solve():
   p.stdin.write('-1\n');break
  a=set(s.get_model())
  p.stdin.write(' '.join(str(next(x for x in bits(m) if choice(i,x) in a))for i,m in enumerate(dom))+'\n')
 elif not line:break
 elif line.startswith('7680 '):
  print(line.strip());break
 else:
  w=list(map(int,line.split()))
  s.add_clause([-event(i,u)for i,u in zip(w[0::2],w[1::2])])
p.stdin.close()
print(p.stdout.read(),end='')
if p.wait()!=0:raise RuntimeError('search failure')
