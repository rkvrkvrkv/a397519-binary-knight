"""2-by-m cover (m<=8) and nine-row threshold. Only integer arithmetic."""
from itertools import combinations, product
from math import gcd
assert __debug__
COVER={
 3:[('000','012',[])],
 4:[('000','0123',[])],
 5:[('121','03214',['002203']),('131','23041',['100112'])],
 6:[('000','024135',[])],
 7:[('121','3412506',['00022003','02022025','10000112']),
    ('151','5416032',['00222205','01001012','11001113']),
    ('122','4501362',['00101012','01110012','10000101']),
    ('251','6530421',['02020225','02200023','20222205'])],
 8:[('131','25316407',['010111103']),('151','61370524',['100001012'])],
}
def edges(m,L,p,R):
 W=[set() for _ in range(m)]
 cut={x%m for x in (*range(L-1),*range(p,p+R-1))}
 for i in range(m):
  if i not in cut:
   j=(i+1)%m
   W[i].add(j);W[j].add(i)
 for i in range(L):
  for j in range(p,p+R):W[i].add(j%m)
 return W
def hall(m,W):
 out=[]
 for bits in range(1,1<<m):
  S={i for i in range(m)if (bits>>i)&1}
  N=set().union(*(W[i] for i in S))
  out.append([int(i in S)+int(i in N)for i in range(m)]+[len(N)])
 return out
def slack(c,v):return c[-1]*v[-1]-sum(x*y for x,y in zip(c[:-1],v[:-1]))
def vertex(A):
 A=list(A);m=len(A)
 for i in range(m):
  p=next((j for j in range(i,m) if A[j][i]),None)
  if p is None:return
  A[i],A[p]=A[p],A[i]
  for j in range(m):
   if j!=i and A[j][i]:
    X=A[j];Y=A[i];a,b=Y[i],X[i]
    A[j]=[a*x-b*y for x,y in zip(X,Y)]
 d=1
 for i in range(m):d*=abs(A[i][i])
 v=[r[-1]*d//r[i] for i,r in enumerate(A)]+[d]
 g=gcd(*v)
 return tuple(x//g for x in v)
def vertices(m,extra):
 H=[[int(i==j-1)-int(i==j) for i in range(m)]+[int(j==m)]for j in range(m+1)]+extra
 row=[2]*m+[m]
 out=set()
 for active in combinations(H,m-1):
  v=vertex((row,)+active)
  if v and all(slack(c,v)>=0 for c in H):
   assert slack(row,v)==0 and all(slack(c,v)==0 for c in active)
   out.add(v)
 return out
def prove_small():
 for m,templates in COVER.items():
  lists=[];n=0
  for code,perm,cuts in templates:
   P=list(map(int,perm));assert sorted(P)==list(range(m))
   W=edges(m,*map(int,code));F=hall(m,W)
   G=[list(map(int,s))for s in cuts];assert all(len(c)==m+1 for c in G)
   V=vertices(m,G);assert V
   for v in V:
    ordered=[v[i] for i in P]+[v[-1]]
    assert min(slack(c,ordered)for c in F)>=0
   lists.append(G);n+=len(V)
  q=0
  for choice in product(*lists):
   opposite=[[-x for x in c]for c in choice]
   V=vertices(m,opposite)
   assert any(all(slack(c,v)==0 for v in V)for c in choice)
   q+=1
  print(m,'templates',len(templates),'vertices',n,'violating systems excluded',q,flush=True)
def prove_nine():
 def v(low,x,d):return [(10*x if i in low else 9*d-8*x) for i in range(9)]+[10*d]
 W=edges(9,1,0,1);F=hall(9,W)
 for t in [(1,12),(1,2)]:
  assert all(slack(c,v({1,3,6,8},*t))>=0 for c in F)
 count=0
 for L,R in product((1,2),repeat=2):
  for p in range(L-1,9-R+2):
   F=hall(9,edges(9,L,p,R))
   for S in combinations(range(9),4):
    a=v(S,0,1);b=v(S,1,12)
    assert any(slack(c,a)<0 and slack(c,b)<=0 for c in F),(L,R,p,S)
    count+=1
 print('9 rows, t in (0,1/2], exact threshold 1/12, exclusions:',count)
if __name__=='__main__':prove_small();prove_nine()

