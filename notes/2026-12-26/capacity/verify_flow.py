"""Rational certificate of a lower bound for the knight strip capacity.
Requires standard Python only. All mathematical comparisons use integers.
"""
from collections import Counter,defaultdict
import sys
if not __debug__:raise SystemExit("use Python without optimization")
def log_lower(d,n,bits):
 # floor of 2^bits log2(d/n), with possible conservative rounding down.
 base=1<<96;x=d*base//n;a=0
 while x>=base*2:x//=2;a+=1
 for _ in range(bits):
  x=x*x//base;a*=2
  if x>=base*2:x//=2;a+=1
 return a
def certify(name,boundnum=8039,boundden=10000):
 F={};A=Counter();B=Counter();out=defaultdict(list)
 with open(name) as f:
  m,k=map(int,f.readline().split());assert m>=5 and k>=2
  rot=lambda x,j: ((x<<j)|(x>>(m-j)))&((1<<m)-1)
  for line in f:
   a,b,c,v=map(int,line.split())
   assert 0<=min(a,b,c)<=max(a,b,c)<(1<<m) and v>0
   assert not (a&(rot(b,2)|rot(b,m-2)))
   assert not (b&(rot(c,2)|rot(c,m-2)))
   assert not (a&(rot(c,1)|rot(c,m-1)))
   assert (a,b,c) not in F
   F[a,b,c]=v;A[a,b]+=v;B[b,c]+=v
 assert A==B and A
 for (a,b,c),v in F.items():
  assert F[rot(a,1),rot(b,1),rot(c,1)]==v
 state={s:i for i,s in enumerate(A)}
 for (a,b,c),v in F.items():out[state[a,b]].append((c&1,state[b,c],v))
 weights=list(A.values());S=len(weights);Q=1<<60
 prev=[[Q] for i in range(S)]
 # Each word code stores the earliest emitted bit in the highest position.
 for t in range(k):
  nxt=[]
  for i in range(S):
   row=[0]*(2<<t)
   for bit,j,v in out[i]:
    start=bit<<t
    for z,b in enumerate(prev[j]):row[start+z]+=v*b
   nxt.append([z//weights[i] for z in row])
  prev=nxt
 # For a pair of prefix probabilities x,y, its contribution is
 # x log2(1+y/x)+y log2(1+x/y), increasing in both arguments.
 # Lower-bound H at the smaller normalized fraction rounded down.
 D=1<<15;bits=24
 grid=[0]+[z*log_lower(D,z,bits)+(D-z)*log_lower(D,D-z,bits) for z in range(1,D//2+1)]
 value=0
 for i in range(S):
  total=0
  for j in range(0,1<<k,2):
   x=prev[i][j];y=prev[i][j+1]
   if x and y:total+=(x+y)*grid[D*min(x,y)//(x+y)]
  value+=weights[i]*total
 den=sum(weights)*Q*D*(1<<bits)
 print('period, depth, states, edges, mass',m,k,S,len(F),sum(weights))
 print('lower bound',value,'/',den,'approx',value/den)
 assert value*boundden>boundnum*den
 print('certified strict lower',boundnum,'/',boundden)
if __name__=='__main__':certify(sys.argv[1] if len(sys.argv)>1 else 'flow8_10.txt')
