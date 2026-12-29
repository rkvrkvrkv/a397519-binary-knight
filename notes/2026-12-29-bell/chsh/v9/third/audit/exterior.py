"""Mass lower bound via one deterministic field and a common sign.
Uses packed or ordinary GMP with the same basis as check_fields.py."""
from fractions import Fraction as Q
import check_fields as cf
from fast import fast
import numpy as np
from math import gcd
P=[479142,1283204,2424579,2880308,3682763,3253635,3253691]
S=[287502,863577,2523319,4733347,5919225,7788250,10000000]
K=Q("1.2")
D=Q(".196405")
def vec(center):
 if center:return [[1],[1],[0],[1],[1],[1],[0]]
 p,q=cf.bern(P),cf.bern(S)
 pp,qq=cf.mul(p,p),cf.mul(q,q)
 dp,dq=cf.add(cf.poly(cf.A**2),pp),cf.add(cf.poly(cf.A**2),qq)
 cp,cq=cf.add(cf.poly(cf.A**2),-pp),cf.add(cf.poly(cf.A**2),-qq)
 n,k=12071,5000
 T=cf.poly(n*n,0,k*k); C=cf.poly(n*n,0,-k*k); U=cf.poly(0,2*n*k)
 return [cf.mul(Z,dp,dq) for Z in [T,C,U]]+[cf.mul(T,cp,dq),cf.mul(T,cq,dp),cf.mul(T,cp,cq),4*cf.A**2*cf.mul(T,p,q)]
def run():
 J=(Q(0),Q(1));total=0
 for center in (True,False):
  V,W=cf.convert(vec(center),J),cf.convert(vec(False),J)
  for ell in (1,-1):
   a,b=(1,2) if ell==1 else (2,1)
   den=1000000
   H=[(int((D+K-Q(3,4))*den),V[0],W[0]),(ell*den//4,V[5],W[5]),(den//4,V[6],W[6])]
   Z=[(-int(K*den),V[1],W[a]),(den//8,V[3]+V[4],W[3]+ell*W[4])]
   X=[(-int(K*den),V[2],W[b]),(den//8,V[3]-V[4],W[3]-ell*W[4])]
   leaves,depth=fast(H,Z,X,packed=True)
   print("center",center,"ell",ell,"leaves",leaves,"depth",depth,flush=True)
   total+=leaves
 print("PASS",total,"leaves")
 t=Q("2.82842712474619"); assert t*t<8
 k=Q(".6615374")
 assert (k-K/t)/D>Q('1.20808')
 assert t-1/Q('1.20808')>Q('2.00066')
 assert (Q('.00001')*Q('1.20808')+k-Q('1.87110')/t)/Q('.30')>Q('.000052')
 assert (Q('.0001')*Q('1.20808')+k-Q('1.87110')/t)/Q('5.0001')>Q('.0000248')
 print('n >',float((k-K/t)/D))
if __name__=='__main__':run()
