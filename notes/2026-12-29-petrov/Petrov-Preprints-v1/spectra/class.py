from normals import *
from itertools import permutations
def canon(s):
 # swap gaps arbitrarily; permute rows with identical fingerprints
 def fp(i):return tuple(sorted((sum(x<3 for x in t),tuple(sorted(len(col[j])for j in t)))for t in s if i in t))
 col=[[t for t in s if i in t]for i in range(10)]
 groups={}
 for i in range(10):groups.setdefault((i>=3,fp(i)),[]).append(i)
 opt=None
 for P in product(*(permutations(groups[g]) for g in sorted(groups))):
  v=sum(P,());p=[v.index(i)for i in range(10)]
  a=tuple(sorted(sum(1<<p[z]for z in t)for t in s))
  if opt is None or a<opt:opt=a
 return opt
