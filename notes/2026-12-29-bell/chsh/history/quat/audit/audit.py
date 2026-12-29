"""Independent evaluations of both certificates against actual channels and
the full physical symmetry orbit. These identities check the implementation.
The continuum proof uses check.py and cap_exact.py, not sampling."""
import numpy as np
from math import isqrt
from fractions import Fraction as F
import check as c
from symmetry import direct
import json
if not __debug__:raise RuntimeError('Assertions required')
arr=c.arr
def rt(A):return arr([2*A[1],A[0]])
def mult(A,B):
 a,b=A;x,y=B
 return arr([a*x+2*b*y,a*y+b*x])
def rot(q):
 w=q[0];v=q[1:];x,y,z=v
 return (w*w-v@v)*np.eye(3,dtype=object)+2*np.outer(v,v)+2*w*arr([[0,-z,y],[z,0,-x],[-y,x,0]])
def inputdata(d,i,a,b):
 m=len(d['rows'][0][0])-1
 A=arr(d['rows'][i])@arr([a**k*b**(m-k) for k in range(m+1)])
 B=d['B']*b**m
 P=np.eye(3,dtype=object)[[1,0,2]]
 mats=np.zeros((10,2,3,4),dtype=object)
 for j,r in enumerate([0,1,5,6]):
  mats[r,0,:,1:]=2*rot(A[8*j:8*j+4])
  mats[r,1,:,1:]=2*P@rot(A[8*j+4:8*j+8])@P
 for j,r in enumerate([2,3,4,7,8,9]):
  s,z,y,h=A[32+4*j:36+4*j]
  mats[r,:,2,0]=2*B*h
  mats[r,0,:,1:]=2*B*np.diag(arr([s,z,y]));mats[r,1,:,1:]=2*B*np.diag(arr([z,s,y]))
 p=d['P'][i]*a+d['P'][i+1]*(b-a);q=10**6*b
 den=arr([q*q+3*p*p,-2*p*p])
 co=arr([q*q-3*p*p,2*p*p]);si=arr([-2*p*q,2*p*q])
 vec=arr([a**k*(b-a)**(2*m+2-k) for k in range(2*m+3)])
 return mats.reshape(10,24),2*B*B,den,co,si,vec
def test(path):
 c.init(path,False)
 d=json.load(open(path));m=len(d['rows'])
 if path=='proof.json':assert 'cap' not in d and F(d['k'])==F('0.66158062')
 if path=='cap.json':assert F(d['cap'])==F(171,500) and 'k' not in d
 W=arr(d['W']*2)
 orbit=direct(0,0).astype(object)
 # factor 32, no normalization of channel responses
 live=[(t,u,v,orbit[t,:,:,u,v]) for t in range(2) for u in range(4) for v in range(4) if np.any(orbit[t,:,:,u,v])]
 out=[]
 for j in range(m):
  i=(j*7+1)%m
  i,j=sorted([i,j])
  A,a,n,x,y,V=inputdata(d,i,1+i%4,7)
  B,b,N,X,Y,U=inputdata(d,j,2+j%5,11)
  B=np.roll(B,5,axis=0)
  mean=np.zeros((2,4,4),dtype=object)
  for t,u,v,M in live:mean[t,u,v]=sum(W*((A@M)*B).sum(axis=1))
  assert all(q%4==0 for q in mean.flat)
  mean//=4
  den=mult(n,N)
  if 'k' in d:
   k=F(d['k']);q=k.denominator;kk=arr([8*k.numerator,0])
  else:
   t=F(d['cap']);q=2*t.denominator;kk=arr([2*q,2*q+t.denominator-t.numerator])
  f=8*a*b*sum(W)
  for e,C in c.blocks(i,j):
   H=mult(den,q*(mean[:,0,0]+e*mean[:,3,3])+f*(rt(kk)-arr([3*q,0])))
   Z=q*mult(den,mean[:,1,1]-e*mean[:,2,2])-f*mult(kk,mult(x,X)+e*mult(y,Y))
   R=q*mult(den,mean[:,2,1]+e*mean[:,1,2])-f*mult(kk,mult(y,X)+e*mult(x,Y))
   assert np.array_equal(V@C@U,arr([H,Z,R])),(i,j,e)
   out.append((i,j,e))
 print('PASS:',path,len(out),'sector evaluations using the 16 physical transformations')
def constants():
 # Exact enclosures obtained using rational endpoint arithmetic.
 lo=F(isqrt(2*10**90),10**45);hi=lo+F(1,10**45)
 l=F('2.07261202678387644')
 k=F('.66158062')
 u=2*hi-1/(2*k);u0=2*lo-1/(2*k);old=2*lo-F(250000000,330791613)
 assert u<F('2.07266133462979')
 assert u-l<F('.000049307845911')
 assert F('.056937')<1-(u-l)/(old-l)<F('.056939')
 t=1-2*(u-2)/((1-hi/2)*(2*lo-u))
 assert t>F('.34349684')
 assert (1-lo/2)*(F('.3435036')-t)/4<F('.000000495')
 assert 1-2*(l-2)/((1-lo/2)*(2*hi-l))<F('.343986')
 assert (u-l)/(2*(2*lo-l))<F('.00003262')
 assert F('.58608')**2<t
 gap=(1-lo/2)*(F('.3435036')-t)
 assert gap<F('.00000198') and 4*gap*hi<F('.00335')**2
 assert F(2*3*11,11*11+3*3)==F(33,65)
 print('PASS: outward decimal inequalities')
if __name__=='__main__':
 constants()
 test('proof.json')
 test('cap.json')
