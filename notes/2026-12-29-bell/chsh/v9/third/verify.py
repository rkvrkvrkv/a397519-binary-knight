"""Standard library exact verification, integer Bernstein coefficients."""
from math import comb,lcm,isqrt
from fractions import Fraction as Q
import sys
if not __debug__: raise RuntimeError("Enable assertions")
D=10**10
P=20710678119
B=50000000000
def add(*a):
 return [sum(r[i] for r in a if i<len(r)) for i in range(max(map(len,a)))]
def scale(a,f):return [z*f for z in a]
def mul(a,*rest):
 for b in rest:
  r=[0]*(len(a)+len(b)-1)
  for i,t in enumerate(a):
   for j,s in enumerate(b):r[i+j]+=t*s
  a=r
 return a
def fit(a,b,c,d):
 return [2*a,-11*a+18*b-9*c+2*d,18*a-45*b+36*c-9*d,-9*a+27*b-27*c+9*d]
def vec(points,i,N):
 A=(B*N)**2
 tt=[P*i,P]
 def row(j):
  p=fit(*(r[j] for r in points))
  pp=mul(p,p)
  return [add([4*D*D],pp),add([4*D*D],scale(pp,-1)),scale(p,4*D)]
 a,b,c,d=[row(j) for j in range(4)]
 T=add([A],mul(tt,tt)); C=add([A],scale(mul(tt,tt),-1)); S=scale(tt,2*B*N)
 v=[mul(t,a[0],b[0],c[0],d[0]) for t in (T,C,S)]
 for f,g,h,z in ((a,c,b,d),(b,d,a,c)):
  Z=mul(T,h[0],z[0])
  r=mul(Z,f[1],g[0]);s=mul(Z,f[0],g[1])
  v.extend([mul(Z,f[2],g[2]),mul(Z,f[1],g[1]),add(r,s),add(r,scale(s,-1))])
 n=len(v[0])-1
 m=lcm(*(comb(n,j) for j in range(n+1)))
 return [[sum(q*comb(k,j)*(m//comb(n,j)) for j,q in enumerate(p[:k+1])) for p in v] for k in range(n+1)]
def halves(tab):
 H=tab
 lo=[];hi=[]
 while len(H)>0:
  lo.append(scale(H[0],2**(len(H)-1)));hi.append(scale(H[-1],2**(len(H)-1)))
  H=[add(a,b) for a,b in zip(H,H[1:])]
 return lo,hi[::-1]

M=10**18
ERR=10**4*M
def reduce(A):
 r=[]
 for a in A:
  assert a[0]>0
  b=[q*M//a[0] for q in a]
  assert max(map(abs,b))<=3*M
  r.append(b)
 return r
def triples(a,b,K):
 w1,w2=2*P1,2*(D-P1)
 s=8*K;t=2*(4*K-3*D)
 h=t*a[0]*b[0]+w1*a[3]*b[3]+w2*a[7]*b[7]
 d=w1*a[4]*b[4]+w2*a[8]*b[8]
 q,r=h+d,h-d
 zp=P1*a[5]*b[5]+(D-P1)*a[9]*b[9]-s*a[1]*b[1]
 xp=P1*a[6]*b[6]+(D-P1)*a[10]*b[10]-s*a[2]*b[2]
 zm=P1*a[5]*b[6]+(D-P1)*a[9]*b[10]-s*a[1]*b[2]
 xm=P1*a[6]*b[5]+(D-P1)*a[10]*b[9]-s*a[2]*b[1]
 return q,r,zp,xp,zm,xm
def test(A,B,K,cap):
 e=ERR*D
 u=reduce(A);v=reduce(B)
 for a in u:
  for b in v:
   q,r,zp,xp,zm,xm=triples(a,b,K)
   q-=e;r-=e
   Z=(abs(zp)+e)**2+(abs(xp)+e)**2
   X=(abs(zm)+e)**2+(abs(xm)+e)**2
   if q<0 or r<0 or q*q<Z:return False,'positive'
   w=r+6*D*(a[1]-a[2])*(b[1]-b[2])-e
   if w<0 or w*w<X:return False,'weighted'
   if r*r<X:
    if (r+cap*M*M)**2<X:return False,'cap'
    g=(q+r)**2-Z-X
    if g<0 or g*g<4*Z*X:return False,'sum'
 return True,None
def origin(A,K):
 n=len(A)-1
 v=min(a[0] for a in A)**2*D
 assert v>0
 C=10**6
 L=100*C
 R=100*C
 T=0
 for i,a in enumerate(A):
  for j,b in enumerate(A):
   q,r,zp,xp,zm,xm=triples(a,b,K)
   assert r>0 and r*r>=zm*zm+xm*xm
   assert q-zp>=0 and q+zp>=0
   R=min(R,(q-zp)*C//v)
   z=i*(i-1)+j*(j-1)
   if z:L=min(L,(q+zp)*n*(n-1)*C//(v*z))
   if i*j:T=max(T,1+abs(xp)*n*n*C//(v*i*j))
   else:assert xp==0
 print("central cell",L,R,T,flush=True)
 assert 2*L*R>=T*T
def solve(i,j,A,B,K,depth=0,cap=None):
 if cap is None: cap=0 if i<2 or j<35 else 2200000000
 ok,reason=test(A,B,K,cap)
 if ok:return 1,depth
 if depth>=8:
  raise AssertionError((i,j,reason))
 x=[solve(i,j,a,b,K,depth+1,cap) for a in halves(A) for b in halves(B)]
 return sum(t[0] for t in x),max(t[1] for t in x)
def run(name,K):
 global P1
 lines=open(name).read().splitlines(); P1=int(lines[0].split()[1]); assert 0<=P1<=D
 data=[list(map(int,l.split())) for l in lines[1:]]
 N=(len(data)-1)//3
 assert N*3+1==len(data) and all(len(r)==4 for r in data) and data[0]==[0]*4
 assert D<K<2*D and N==64
 assert P*P+2*P*B>B*B
 tabs=[vec(data[i*3:i*3+4],i,N) for i in range(N)]
 origin(tabs[0],K)
 leaves=depth=0
 for i in range(N):
  for j in range(i,N):
   if i==j==0:continue
   a,b=solve(i,j,tabs[i],tabs[j],K)
   leaves+=a;depth=max(depth,b)
 print('PASS',name,K,N,leaves,depth,flush=True)
 V=tabs[-1]
 for _ in range(10):V=halves(V)[1]
 checks=[solve(i,63,a,V,K,cap=0) for i,a in enumerate(tabs)]
 print('Endpoint collar:',sum(c for c,d in checks),'leaves',flush=True)
 t0=Q('2.82842712474619');t1=t0+Q(1,10**14)
 assert t0*t0<8<t1*t1
 assert Q(B-P,B)>0 and (P*(2**16-1))**2+2*(P*(2**16-1))*(B*2**16)<(B*2**16)**2
 z=Q('2.07261682935828')
 delta=1/(2*(t1-z))-Q(K,D)/t0
 assert 4*delta/Q('.11')>Q('.00004351')
 assert 4*delta*(t0-Q('2.072661312'))/Q('.11')>Q('.00003288')
 assert t1-t0*D/(2*K)<Q('2.072615462114')
 print('Scalar checks PASS')
if __name__=='__main__':run('repaired.txt',18711190000)
