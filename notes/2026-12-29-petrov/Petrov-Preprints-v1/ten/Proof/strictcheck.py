"""Cross-check last LP step by exact extreme-point enumeration."""
from hallcert import vertex,slack
from itertools import combinations
def vertex_test(n,A):
 H=[[int(i==j)*-1 for i in range(n+1)]+[0]for j in range(n+1)]
 # n barycentric coordinates, t, right-hand side
 H+=[[0]*n+[10,1]]+[[-x for x in a]+[b,0] for a,b in A]
 H=sorted(set(tuple(v) for v in H))
 E=[1]*n+[0,1]
 upper=lower=False
 for F in combinations(H,n):
  v=vertex([E]+list(F))
  if v and min(slack(g,v) for g in H)>=0:
   upper |= v[-2]>0
   lower |= 10*v[-2]<v[-1]
   if upper and lower:return True
 return False
if __name__=='__main__':
 import strict as z
 count=0
 def check(n,A):
  global count
  count+=1
  t=vertex_test(n,A)
  assert t==z.original(n,A)
  return t
 z.original=z.exists;z.exists=check
 for name,V in z.domains():assert z.test(V) is None
 print('PASS, exact LPs',count)
