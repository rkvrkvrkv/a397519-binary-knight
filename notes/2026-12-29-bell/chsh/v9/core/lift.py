"""Verify the explicit local channel displacement and the combined slope."""
import json, math
from fractions import Fraction as F
from pathlib import Path
C=math.comb
if not __debug__: raise RuntimeError("Enable assertions")
data=json.loads((Path(__file__).resolve().parents[1]/'upper'/'final.json').read_text())
P=data['P'];B=data['B']; W=data['W']
r=F('.41421356238');T=F('0.41421356237')
assert T*T+2*T<1<r*r+2*r
assert (1-r/32/r)/(1+T*r/32)<F(97,100)
assert P[23]==750000 and P[24]==999400
assert P[24]-(P[24]-P[23])//10>970000
def sq(z):
 return [sum(z[i]*z[j-i] for i in range(max(0,j-15),min(15,j)+1)) for j in range(31)]
def certify(p,d): # change u to (1+(d-1)t)/d, d=0 stands for whole interval
 if d:
  p=[sum(p[j]*C(j,i)*(d-1)**i*d**(30-j) for j in range(i,31)) for i in range(31)]
 scale=(d or 1)**30*B**2
 return min(F(sum(p[i]*C(30-i,j-i) for i in range(j+1)),scale*C(30,j)) for j in range(31))
bounds=[]
for i in range(24):
 for j in range(8):
  q=data['rows'][i][4*j:4*j+4]
  p=[-sum(x) for x in zip(*(sq(z) for z in q))]
  p[0]+=B**2
  bounds.append(certify(p,10 if i==23 else 0))
eps=F(2,10**12)
assert min(bounds)>eps and F(sum(W[:2]),sum(W))>F('.08')
eta=F('.08')*eps**2
delta=eta/(eta+F('.11'))
k=F('0.66158055')
t=F(math.isqrt(8*10**100),10**50)
l=F('1.871119')/t
assert delta*(k-l)>F(1,10**28) and t*t<=8
print('Slope improvement > 1e-28 by local common sign and sector mixing')
print('Certified quaternion bounds:',len(bounds),'minimum > 2e-12')
print('PASS')
