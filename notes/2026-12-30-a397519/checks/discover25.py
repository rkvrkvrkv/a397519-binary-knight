"""Optional search for the interior certificate. Run only in a temporary directory.
A changed LP basis may require checking additional nonprincipal ideals. The retained
integer certificate in the archive verifies all ideals, with no solver dependency.
"""
import numpy as np
from math import log2
from scipy.optimize import linprog
from scipy.sparse import coo_array
from itertools import product
from time import time
import json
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
def nat(x):return ((x>>2)&m)
N=M+1
def top(x):return N if x==N else x>>1
def bot(x):return N if x==N else x%(N//2)
w=n-2;m=(1<<w)-1;mid=lambda a:(a>>1)&m
for a in range(M+1):
 for b in range(M+1):
  f=m&~((a&M)|((a&M)>>1)|(b&M)|((b&M)>>2))
  for z in [0]:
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
   if z==0:
    add(i,('f',f),1)
    for S in [14]:
     if f&S==S:
      add(i,('supply',S),-2**((S|(S<<2)).bit_count()))
for a in range(M+1):
 i=col(('p',a));add(i,('word',a),-1)
 add(i,('x',mid(a)),1)
 for S in [14]:
  if (((a|(a>>2)) & (S|(S<<1))) ==(S|(S<<1))):
   add(i,('supply',S),1)
  if a==0:add(col('sl'),('supply',S),1)
 for j in range(n):
  b=a^(1<<j)
  add(i,('down',max(a,b),j),1 if a>b else -1)
  if a>b:add(col('sl'),('down',a,j),1)
for q in [5]:
 for a in range(M+1):
  z=P['word',a]
  p=desc.index(('p',a))
  add(p,('grow',q),int(a&((1<<(q-1))-1)==(1<<(q-1))-1)-2**(2*q+2)*int(a&((1<<q)-1)==(1<<q)-1))
 add(col('sl'),('grow',q),1)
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
Q=10**11
V=[[k,round(r.eqlin.marginals[i]*Q)] for k,i in P.items()
   if k[0]!='d' and abs(r.eqlin.marginals[i])>1.e-10]
# This version of the search leaves two propagation tests active.
# Give the rounded inequalities on present triples a 128-unit reserve.
for row in V:
 if row[0]=='one':row[1]-=128
json.dump(dict(Q=Q,dual=V),open("interior25.json","w"),separators=(',',':'))


