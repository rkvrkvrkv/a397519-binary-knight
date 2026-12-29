import functools
def proof(U,H,k):
 A=[tuple(i for i,v in enumerate(a)if v)for a in U if all(x<=y for x,y in zip(a,H))]
 J=[[j for j,col in enumerate(A)if i in col]for i in range(len(H))]
 @functools.lru_cache(maxsize=60000)
 def visit(v):
  if not any(v):return ()
  opt=None
  for i,q in enumerate(v):
   if q:
    cand=[j for j in J[i] if all(v[r]for r in A[j])]
    if not cand:return None
    if opt is None or len(cand)<len(opt):opt=cand
  for j in opt:
   w=list(v)
   for i in A[j]:w[i]-=1
   z=visit(tuple(w))
   if z!=None:return (j,)+z
  return None
 p=visit(tuple(k*x for x in H))
 if p is None:return
 return [A[j]for j in p]
