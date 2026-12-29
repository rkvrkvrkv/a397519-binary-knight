"""Direct schedule, 13 parameters. Run with Python 3, no -O."""
import json,runpy
from pathlib import Path
assert __debug__
def params(M):
 a,b,c,d,e,f,g=[M[i:i+3]for i in range(0,21,3)]
 k=sum(a)//3
 assert min(M)>=0 and k>0 and all(sum(M[i:i+3])==3*k for i in range(0,21,3)) and all(sum(M[j::3])==7*k for j in range(3))
 return k,a[1],a[2],b[1],b[2],d[0],d[2],e[0],e[2],f[0],f[1],g[0],g[1]
def scores(M):
 k,p,r,P,R,b,q,B,Q,x,y,X,Y=params(M)
 return [k-P-X-2*Y,k-p-X-2*Y,k-x-y-X-Y,k-2*(x+y),y-b-B-q-Q,Y-b-B-q-Q,x-p-r-P-R,X-p-r-P-R]+[a-p-P-h for a in (b,B) for h in (r,R)]+[d-b-B-c-h+g for d,c in ((y,X),(Y,x))for h in (q,Q)for g in (p,P)]
def plan(M):
 k,p,r,P,R,b,q,B,Q,x,y,X,Y=params(M)
 assert min(scores(M))>=0 and k%2==0
 l=k//2
 delta=X+Y-l
 assert 0<=delta<=r+R+q+Q
 u,U,v,V=0,0,0,0
 u=min(delta,r);U=min(delta-u,R);v=min(delta-u-U,q);V=delta-u-U-v
 assert 0<=V<=Q
 r-=u;R-=U;q-=v;Q-=V
 a=b-P-R;d=B-p-r
 t=X-u-U+d
 z=y-r-Q
 L=[
 [('-36',l-z),('-63',z)],
 [('346',l-t-a),('436',a)],
 [('243',3*l-P-R-q),('423',P),('432',R),('234',q)],
 [('247',k+t-U-v),('742',U),('274',v)],
 [('27-',l-t)],
 [('75-',t-d),('57-',d)],
 [('157',3*l-t-u-V),('751',u),('175',V)],
 [('156',3*l-p-r-Q),('516',p),('561',r),('165',Q)],
 [('136',t)],
 [('3-6',l-x),('6-3',x)]]
 assert min(n for w,n in sum(L,[]))>=0
 return [(w,n)for w,n in sum(L,[])if n]
if __name__=='__main__':
 X=runpy.run_path('Petrov-Parity.py')
 def test(M):
  P=plan(M);X['amounts'](P,M,0,0)
  assert sum(n for w,n in P)==15*params(M)[0]//2
 for j in (0,1):
  k,M,_=json.load(open('min%d.json'%j));assert min(scores(M))>0
  test([2*u for u in M])
  print(k,plan([2*u for u in M]))
 for u in json.load(open('inbasis.json')):
  k=u[0]*2
  M=sum(([a,b,3*k-a-b]for a,b in zip(u[1::2],u[2::2])),[])
  M+=[7*k-sum(M[j::3]) for j in range(3)]
  test(M)
 print('direct construction verified on all 65 test vectors')
