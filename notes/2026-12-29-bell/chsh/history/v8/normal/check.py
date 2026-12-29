"""Exact verification of the two inequalities on their whole angle rectangle."""
from fractions import Fraction as F
v,w=F(211,1000),F(199,1000)
u=v-w
s0=F(93,100)
top=F(14142135623731,10**13)
lo=F(14142135623730,10**13)
assert lo*lo<2<top*top
R=1/lo
c=1-R
assert 0<u<v and v<c*s0 and (c+v)*s0**2>v+u
assert 2*v*v>w*w*top and w*w*lo>v*v
A=min(-v*v/c-u*u/(1-s0*s0), c*s0*s0-2*v*s0-u, c-2*v-2*u)
U=-2*v-A+w*w*top+v*v
b=top/(1+lo/2)
denom=c-v*v*b
assert denom>0
V=-2*v+v*v*max(2+1/(c+v),1+1/(1+lo/2)+1/denom)
assert U<0 and V<0
print('scalar bounds',float(U),float(V))
for k in [F(3307903,5000000),F(6617,10000)]:
 print('slope',float(k))
 for l,r in [(45,51),(47,49),(48,48)]:
  out=[]
  for i in (l,r):
   for j in (l,r):
    p=F(i,1000); q=F(j,1000)
    C=lambda z:(1-z*z)/(1+z*z)
    S=lambda z:2*z/(1+z*z)
    f=2*(1+2*v)+8*k*(C(p)*C(q)-S(p)*S(q)+v*(C(p)+S(p)+C(q)+S(q))-(1+2*v)*top)
    out.append((U-f,2*(f-V)))
  print(l,r,float(max(a for a,b in out)),float(min(b for a,b in out)))
  if l==45 and k==F(3307903,5000000):
   assert max(a for a,b in out)<-F(1016,10**6)
   assert min(b for a,b in out)>F(2029,10**5)
  if l==45 and k==F(6617,10000):
   assert max(a for a,b in out)<-F(473,10**6)
   assert min(b for a,b in out)>F(19203,10**6)
assert 1/(4*(lo-1))+(1-F(34224,10**5))/(8*lo)<F(6617,10**4)
x=F(66153,10**5)*8
assert 2*x-x*x/(1+top)<-1
p=F(48,1000)
for D,target in [(U,F(2073034,10**6)),(V,F(2075316,10**6))]:
 assert D<0
 score=(2*(C(p)**2-S(p)**2)+4*v*(C(p)+S(p))-D*lo)/(1+2*v-D/2)
 assert score>target and score<2*lo
 print('restricted score lower bound',float(score))
for budget,target in [(F(33981,10**5),F(2073034,10**6)),(F(31712,10**5),F(2075316,10**6))]:
 ku=1/(4*(lo-1))+(1-budget)/(8*lo)
 assert 2*top-1/(2*ku)<target
