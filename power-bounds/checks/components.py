"""Independent set implementation of the graph and a two-pass component check."""
from itertools import product,combinations
from collections import defaultdict
def N(S,d):return {j for i in S for j in (i+d,i-d) if j>=0}
def OK(S):
 return all(not p<=S for p in ({0,1},{0,3},{1,2},{1,4}))
M=[frozenset(s) for i in range(9) for s in combinations(range(8),i) if OK(set(s))]
D=defaultdict(set)
for x,y in product(M,repeat=2):
 if N(x,2)&y:continue
 T=N(x,1)|N(y,2)
 forced=set(range(6))-T
 if not OK(forced) or {0,2}<=forced:continue
 for z in M:
  if T & z: continue
  H=z|forced
  if OK(H) and not {0,2}<=H:D[x,y].add((y,z))
print(len(M),len(D),sum(len(v) for v in D.values()))
import sys
sys.setrecursionlimit(10000)
seen=set()
order=[]
R=defaultdict(set)
def rec(x):
 if x in seen:return
 seen.add(x)
 for y in D.get(x,()):
  rec(y)
  R[y].add(x)
 order.append(x)
for x in D:rec(x)
seen=set();C=set()
def rec2(x,S):
 if x in seen:return
 seen.add(x);S.add(x)
 for y in R[x]:rec2(y,S)
for x in reversed(order):
 if x in seen:continue
 S=set();rec2(x,S)
 if len(S)>1 or x in D.get(x,()):C.update(S)
print(len(C), sorted(''.join(map(str,sorted(y))) for y in {y for x,y in C}))
for x,y in C:
 if {0,4}<=y:
  assert all({0,4}<=z for a,z in D[x,y] if (a,z) in C)
for S0,d,T,Y in [({0,5,7},0,{1,4},{0,3}),({1,6,8},1,{0,5,7},{1,4}),({0,7,9},0,{1,6,8},{0,3})]:
 assert not (T&N(S0,2)) and N(T,1)<=N(S0,2)|{d}
 assert not (Y&N(S0,1)) and N(Y,2)<=N(S0,2)|N({d},1)
print("Local reductions hold")
assert (len(M),len(D),sum(len(v) for v in D.values()),len(C)) == (112,804,6576,43)
assert {''.join(map(str,sorted(y))) for x,y in C}==set('04 047 05 15 16 2 25 26 27 256 257 267 2567'.split())

# Print a representation-independent fingerprint of the full cyclic vertex set.
from hashlib import sha256
cycpairs=sorted((sum(1<<j for j in a),sum(1<<j for j in b)) for a,b in C)
print("Cycle states SHA-256:",sha256(repr(cycpairs).encode("ascii")).hexdigest())
