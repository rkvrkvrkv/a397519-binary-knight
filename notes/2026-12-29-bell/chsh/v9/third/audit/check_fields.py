"""Exact certificate on the entire punctured angle square.
Univariate factors in power basis, cleared by a common denominator.
Non-normalized Bernstein on rational intervals, integer de Casteljau checks.
Use Python 3 and NumPy. No optimization or floating-point dependencies.
"""
from functools import lru_cache
from math import comb,lcm,gcd
from fractions import Fraction as Q
import numpy as np
if not __debug__: raise RuntimeError('Assertions required')
A=10**7
arm= [950419,632874,-90277,-675313,656654,-83,
 481397,162135,0,0,0,0,8037139,100,
 1445,0,1146480,2148750,3574679,2573704,3000691,
 6086745,5784220,5747081,0,9857227,5954200,4216984,
 0,0,2132186,888451,4205953,7442512,9999993,
 6088239,6636580,4224133,8829373,10000000,7962290,9999690]
link=[
 539355,159662,-499830,1443655,680693,-35508,
 177829,0,0,0,0,0,
 1800285,1576454,481403,-127424,-564677,-73,
 900969,677626,0,0,0,0,
 7921021,1000,
 2132,150354,1011238,3955529,2755236,2731987,2758365,
 7532772,6418939,5272077,5861788,6507111,6035349,6026841,
 10425,304353,2644559,2790312,6657079,7693038,9932990,
 7570326,7975717,9998429,9916514,10000000,10000000,9990225,
 0,0,619407,819643,3621499,2742762,2641497,
 5715391,5657823,5358228,5826780,6955155,4987192,5187083,
 0,14455,607072,1874875,3504270,5900768,10000000,
 5714890,5759327,7469661,9669324,6019910,5448036,10000000]
K=Q('1.87110')
eta=Q('.4')
cut=Q('.503')
end=Q('.9999')

def add(*t):
 y=np.zeros(max(len(q) for q in t),dtype=object)
 for q in t:y[:len(q)]+=q
 return y
def mul(*t):
 y=np.array([1],dtype=object)
 for q in t:y=np.convolve(y,q)
 return y
def poly(*u):return np.array(u,dtype=object)
def bern(u):
 n=len(u)-1
 return poly(*(comb(n,j)*sum((-1)**(j-i)*comb(j,i)*u[i] for i in range(j+1)) for j in range(n+1)))
def vectors(alpha,r,fields,center,asym):
 # Output is an integer array of power coefficients of rational functions
 # multiplied by a common positive denominator.
 if center:
  return [[1],[1],[0],[0],[0],[0]]+[[1],[1],[1],[0]]*2+[[0]]
 n=12071;k=5000
 D=poly(n*n,0,k*k); C=poly(n*n,0,-k*k); S=poly(0,2*n*k)
 u=poly(0,1);u2=poly(0,0,1)
 alpha=bern(alpha);r=bern(r)
 den=[];nums=[]
 for i in range(2):
  p=bern(fields[7*i:7*i+7]);q=bern(fields[7*i+14:7*i+21])
  pp=mul(p,p); qq=mul(q,q)
  dp=add(poly(A*A),pp);dq=add(poly(A*A),qq)
  cp=add(poly(A*A),-pp);cq=add(poly(A*A),-qq)
  den.append(mul(dp,dq))
  nums.append([mul(cp,dq),mul(cq,dp),mul(cp,cq),4*A*A*mul(p,q)])
 # first six entries give 1,c,s, (alpha-r)c, -alpha*c*c/s-r*s, r/[2(1-c)]
 L=lcm(4*k*k,2*n*k)
 base=[L*A*mul(u2,D),L*A*mul(u2,C),L*A*mul(u2,S),L*mul(u2,C,alpha-r),
       add(-(L//(2*n*k))*mul(alpha,C,C,u),-L*mul(u2,r,S)),(L//(4*k*k))*mul(r,D,D)]
 out=[mul(t,*den) for t in base]
 for i in range(2):
  for f in nums[i]:
   out.append(L*A*mul(f,D,u2,den[1-i]))
 out.append(mul(u2,out[0]) if asym else poly(0))
 g=0
 for a in out:
  for z in a:g=gcd(g,z)
 return [a//g for a in out]

@lru_cache(None)
def transform(n,I):
 # Coefficients in t^i*(1-t)^(n-i), v=l(1-t)+r t
 l,r=I
 q=lcm(l.denominator,r.denominator);a=int(l*q);b=int(r*q)
 T=np.zeros((n+1,n+1),dtype=object)
 for i in range(n+1):
  P=poly(*(comb(i,k)*a**(i-k)*b**k for k in range(i+1)))
  Q=poly(*(comb(n-i,k) for k in range(n-i+1)))
  T[:,i]=mul(P,Q)*q**(n-i)
 return T
def convert(v,I):
 n=max(map(len,v))-1
 U=np.zeros((n+1,len(v)),dtype=object)
 for j,u in enumerate(v):U[:len(u),j]=u
 return (transform(n,I)@U).T
def triples(v,w,ell,lo,otherlo,charge,prob,delta,asym):
 eps=Q(".042") if asym else 0
 eta=Q(".405") if asym else Q(".40")
 h,z,x=[],[],[]
 a,b=(1,2) if ell==1 else (2,1)
 h.append((K-1-delta+charge+Q(1,4),v[0],w[0]))
 z.append((-K,v[1],w[a])); x.append((-K,v[2],w[b]))
 for i,p in [(6,prob),(10,1-prob)]:
  h.append((p*ell/4,v[i+2],w[i+2]))
  h.append((p/4,v[i+3],w[i+3]))
  z.append((p/8,v[i]+v[i+1],w[i]+ell*w[i+1]))
  x.append((p/8,v[i]-v[i+1],w[i]-ell*w[i+1]))
 for flip,m in [(False,otherlo),(True,lo)]:
  F,G=(w,v) if flip else (v,w)
  Z,X=(x,z) if flip and ell==-1 else (z,x)
  def term(T,g,V,W):
   if len(V)>1:T.append((g,W,V) if flip else (g,V,W))
  if m and ell==-1:
   term(h,2*eta,F[5],G[0])
   if eps:term(h,2*eps,F[5],G[14])
   term(Z,-2,F[5],G[a])
  else:
   term(h,eta,F[5],G[0]);term(h,1,F[5],G[a])
   term(Z,-eta,F[5],G[0]);term(Z,-1,F[5],G[a])
   if eps:
    term(h,eps,F[5],G[14]);term(Z,-eps,F[5],G[14])
  term(Z,1,F[3],G[a]);term(X,1,F[4],G[b])
 d=lcm(*(q.denominator for T in (h,z,x) for q,V,W in T))
 def pack(t):return [(int(q*d),V,W) for q,V,W in t]
 return [pack(T) for T in (h,z,x)]
def mat(T):
 return np.stack([q*V for q,V,W in T]).T @np.stack([W for q,V,W in T])
def det(H,Z,X):
 T=[]
 for A,sign in ((H,1),(Z,-1),(X,-1)):
  for i,(q,V,W) in enumerate(A):
   for j in range(i+1):
    p,U,Y=A[j]
    T.append((q*p*sign*(1 if i==j else 2),mul(U,V),mul(Y,W)))
 return mat(T)
@lru_cache(None)
def split(n,right):
 M=np.zeros((n+1,n+1),dtype=object)
 for j in range(n+1):
  for i in range(j+1):M[j,i]=comb(n-i,j-i)*2**(n-j)
 return M[::-1,::-1] if right else M
def bisect(H,G,level=0):
 if H.min()>=0 and G.min()>=0:return (1,level)
 if level>=16:raise ValueError('Subdivision unresolved')
 def subs(M):
  for i in ([0,1] if len(M)>1 else [0]):
   M1=split(len(M)-1,i)@M
   for j in (0,1):
    yield M1@split(len(M[0])-1,j).T
 parts=[bisect(h,g,level+1) for h,g in zip(subs(H),subs(G))]
 return sum(t[0] for t in parts),max(t[1] for t in parts)

def proof(controls,asym=False,fast=None):
 if asym:
  alpha,r,alpha2,r2=controls[:6],controls[6:12],controls[12:18],controls[18:24]
  prob,delta=map(lambda z:Q(z,A),controls[24:26])
  pv,pw=controls[26:54],controls[54:82]
 else:
  alpha=alpha2=controls[:6]; r=r2=controls[6:12]
  prob,delta=map(lambda z:Q(z,A),controls[12:14])
  pv=pw=controls[14:]
 assert min(r+r2)>=0 and len(pv)==len(pw)==28
 assert 0<prob<1 and delta>0
 cut=Q(".526") if asym else Q(".503")
 assert 2*5000*12071*cut/(12071**2+5000**2*cut**2)<(Q(".405")+Q(".042")*cut**2 if asym else Q(".4"))
 assert (2*K-1)**2*8 < (2*K*Q('2.072612'))**2
 total=0
 for center in (True,False):
  V=vectors(alpha,r,pv,center,asym)
  W=vectors(alpha2,r2,pw,False,asym)
  for ell in (1,-1):
   parts=[(Q(0),Q(1))] if ell==1 else [(Q(0),cut),(cut,Q(1))]
   if center and ell==1 and not asym:parts=[(Q(0),end),(end,Q(1))]
   for i,I in enumerate(parts[:1] if center else parts):
    for j,J in enumerate(parts):
     if i>j and not asym:continue
     charge=Q('.3') if center and ell==1 and j==0 and not asym else Q(0)
     H,Z,X=triples(convert(V,I),convert(W,J),ell,i==0,j==0,charge,prob,delta,asym)
     H0=mat(H)
     if fast is None: count,depth=bisect(H0,det(H,Z,X))
     else: count,depth=fast(H,Z,X)
     print("ell",ell,"center",center,"intervals",i,j,"shape",H0.shape,"leaves",count,"depth",depth,flush=True)
     total+=count
 print("PASS",total,"leaves",flush=True)
if __name__=="__main__":proof(arm)
