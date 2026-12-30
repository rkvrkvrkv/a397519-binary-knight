"""Optional rediscovery for Theorem 24. Writes length24.json in the current
working directory. Use a clean temporary directory and copy the checker here.
NumPy, SciPy with HiGHS. A changed solver may choose a different face point,
in which case rational reconstruction may fail. Neither the solver nor this
script is required to verify the two exact certificates distributed in R3.
"""
import numpy as np
from math import log2
from scipy.optimize import linprog
from scipy.sparse import coo_array
from itertools import product
from time import time

n=7
M=(1<<n)-1
P={}
def add(c,row,v):
 if v==0:return
 idx=P.setdefault(row,len(P))
 R.append(idx);C.append(c);W.append(float(v))
R=[];C=[];W=[];cost=[];desc=[]
def col(name,price=0):
 i=len(cost);cost.append(price);desc.append(name);return i
def sub(m):
 t=m
 while True:
  yield t
  if t==0:break
  t=(t-1)&m
def ideals(w):
 if w==0:return [0,1]
 q=ideals(w-1)
 return [a | (b<<(1<<(w-1))) for a in q for b in q if a&b==b]

N=M+1
def top(x):return N if x==N else x>>1
def bot(x):return N if x==N else x%(N//2)
w=n-2;m=(1<<w)-1;mid=lambda a:(a>>1)&m
for a in range(M+2):
 for b in range(M+2):
  f=m&~((a&M)|((a&M)>>1)|(b&M)|((b&M)>>2))
  for z in range(2):
   if a==b==N and z==1:continue
   i=col((a,b,z))
   if a<N:add(i,'one',1)
   add(i,('space',top(a),top(b),z),1)
   add(i,('space',bot(a),bot(b),z),-1)
   add(i,('time',a),1)
   add(i,('time',b),-1)
   add(i,('lag',int(a==N),int(b==N)),1)
   add(i,('lag',int(b==N),z),-1)
   if a<N:add(i,('word',a),1)
   if z==0:add(i,('f',f),1)
for a in range(M+1):
 i=col(('p',a));add(i,('word',a),-1)
 add(i,('x',mid(a)),1)
 for j in range(n):
  b=a^(1<<j)
  add(i,('down',max(a,b),j),1 if a>b else -1)
  if a>b:add(col('sl'),('down',a,j),1)
for d in [sum(1<<j for j in sub(i)) for i in range(1<<w)]:
 s=[z for z in range(m+1) if d>>z&1]
 i=col(('mu',d),log2(len(s))/w)
 for z in s:
  add(i,('d',d,z),1/len(s));add(i,('x',z),-1/len(s))
  for f in s:
   if z&f==z:
    j=col(('y',d,z,f))
    add(j,('d',d,z),-1)
    add(j,('f',f),-1)
A=coo_array((W,(R,C)),shape=(len(P),len(cost))).tocsc()
B=np.zeros(len(P));B[P['one']]=1
print(A.shape,A.nnz,flush=True)
start=time()
r=linprog(cost,A_eq=A,b_eq=B,method='highs-ipm',options={'time_limit':1100,'threads':1})
print(r.message,r.fun,time()-start,flush=True)
assert r.success
primal=r.x.copy()
from fractions import Fraction as F
import json
v={k:r.eqlin.marginals[i] for k,i in P.items()}
y=np.array([v.get(i,0) for i in P])
tight=[i for i,d in enumerate(cost-A.T@y) if abs(d)<1.e-7]
from collections import Counter
print(Counter('edge' if isinstance(desc[i][0],int) else desc[i][0] for i in tight),min(d for d in cost-A.T@y if d>1.e-7))
print(len(P),len(tight),len(y))
from math import gcd,lcm
def normalize(r):
 if not r:return {}
 g=gcd(*r.values())
 if g==0:return {}
 return {k:int(a//g) for k,a in r.items() if a}
def subscaled(r,i,p):
 a=r[i];b=p[i]
 g=gcd(a,b);a//=g;b//=g
 z={k:b*u for k,u in r.items()}
 for k,t in p.items():z[k]=z.get(k,0)-a*t
 return normalize(z)
K=list(P)
order={'space':0,'d':1,'down':2,'word':3,'lag':4,'time':5,'x':6,'f':7}
prio=[(order.get(k[0],8),i) for i,k in enumerate(K)]
def pivot(r):
 return min((i for i in r if i>=0),key=lambda j:prio[j])
basis={}
def insert(r):
 r=normalize(r)
 while r:
  if len(r)==1 and -1 in r:raise ArithmeticError(r)
  i=pivot(r)
  if i not in basis:basis[i]=r;return
  r=subscaled(r,i,basis[i])
insert({P['one']:53795,-1:-18708})
for j in reversed(tight):
 u,v=A.indptr[j:j+2]
 r={int(i):round(float(a)*160) for i,a in zip(A.indices[u:v],A.data[u:v]) if a}
 r[-1]=-round(cost[j]*160)
 insert(r)
print('basis',len(basis),'largest eq',max(map(len,basis.values())),flush=True)
z={-1:F(1)}
for j in sorted(range(len(K)),key=lambda i:prio[i],reverse=True):
 if j not in basis:
  z[j]=F(round(y[j]*10**12),10**12)
 else:
  r=basis[j];z[j]=-sum((a*z[i] for i,a in r.items() if i!=j),F(0))/r[j]
Q=lcm(*(q.denominator for q in z.values()))
print('Q',Q,'max correction',max(abs(float(z[i])-y[i]) for i in range(len(y))),flush=True)
v=[[k,int(z[i]*Q)] for i,k in enumerate(K) if z[i] and k[0]!='d']
sol={'Q':Q,'dual':v}
d=sol
M=lcm(*(F(x).limit_denominator(10**7).denominator for x in primal if x>1.e-10))
d['denom']=M
d['primal']=[]
for k,v in zip(desc,primal):
 if v>1.e-10 and type(k)==tuple and k[0]!='p':
  q=F(v).limit_denominator(10**7)
  assert abs(float(q)-v)<1.e-9
  num=int(q*M)
  d['primal'].append([k,num])
json.dump(d,open("length24.json","w"),separators=(',',':'))



