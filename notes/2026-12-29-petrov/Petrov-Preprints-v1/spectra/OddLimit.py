"""Upper limit on the first possible odd multiplier, if any."""
from margins import *
from math import gcd
from slice import D
def weight(U,c):
 # maximum possible score of a set of columns independent over GF(2)
 piv={};tot=0
 for a,v in sorted(zip(c,U),reverse=True):
  if not a:break
  mask=sum(x<<i for i,x in enumerate(v))
  while mask:
   i=mask.bit_length()-1
   if i in piv:mask^=piv[i]
   else:piv[i]=mask;tot+=a;break
 return tot
def bound():
 ans=[]
 for j,(s,n,h,a,b,c,d,ex)in enumerate(L):
  if j==1 or not ex:continue
  U,ex=dataset(j)
  C=nm.Cone(cone=U)
  Y=C.SupportHyperplanes()
  maxima=[]
  for y in Y:
   v=[sum(x*y0 for x,y0 in zip(g,y))for g in U];assert min(v)>=0
   l=gcd(*(int(z)for z in (np.array(y)@D)))
   if not l:continue
   maxima.append(Fraction(weight(U,v),l))
  mx=max(maxima)
  t=1
  while t<mx or (t==mx and j in [10,37]):t+=2
  print(j,mx,t,flush=True)
  ans.append(t)
 print('global',max(ans))
 assert max(ans)==55
from fractions import Fraction
if __name__=='__main__':bound()
