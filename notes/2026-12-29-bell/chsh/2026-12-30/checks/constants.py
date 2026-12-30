"""Analytic series bound for J and recomputation of objective values from the data."""
from dyadic import *
from pathlib import Path
import sys,json
assert __debug__
top=Path(sys.argv[1])/'code'
def show(x,n=26):
 def dec(i):return str(i//10**n)+'.'+str(i%10**n).zfill(n)
 return '['+dec(x.l*10**n//S)+', '+dec(-((-x.h*10**n)//S))+']'
def atan(k):
 def partial(n):return sum(Q((-1)**i,k**(2*i+1)*(2*i+1)) for i in range(n))
 return interval(partial(62),partial(63))
pi=16*atan(5)-4*atan(239)
u=sq(2);delta=2*u-2;k=1/(2*delta)
d=(2-u)/4
f=term=B(1)
for n in range(60):
 term=term*d*(2*n+1)*(2*n+1)/(4*(n+1)*(n+3))
 f=f+term
f=f+interval(0,term*d/(1-d))
J=3*pi/4*sq(d)*delta*sq(delta)*f
C=4/(3*J);B0=J/sq(12)
for name,a in [('J',J),('C*',C),('x*',k*J/2),('saturation factor',k),('q_half',k/(2*C))]:
 print(name,show(a,38))
assert C>'1.93646045250568309' and C<'1.93646045250568310'
atoms=json.loads((top/'game15f.json').read_text())
b=B('13.5');K=sq(Q(2,3))
lo=K*(2*b*b*sq(b)/5+B('.9')/sq(b)-4/(7*sq(b)*b*b*b))-Q(sum(v+w for _,v,w in atoms),10**11)
rows=json.loads((top/'twelve'/'game_upper.json').read_text())
ds=10**10
v=Q(sum((4*a*r*r-8*ds**3)*w for a,r,w in rows),ds**3*10**15)
b=B('5.5');hi=K*(2*b*b*b*b*b/5+12/(5*b)+5/(14*b*b*b*b*b*b*b))-v
print('objectives only, feasibility checked separately:',show(lo),show(hi))
assert lo>'.9883162' and hi<'.9984280'
def pow56():
 a,b=2*S,3*S
 while b-a>1:
  mid=(a+b)//2
  if mid**6>243*S**6:b=mid
  else:a=mid
 return B(a,b)
c1=2*C*interval(lo,hi)/(pow56()*B0)
print('coefficient if reductions hold',show(c1,15))
assert c1>'7.70892' and c1<'7.78781'
# full B score directly from printed integers, avoiding the knot data
p=B('.621102460269');b=B('.089712087485')
masses=[(60510518283,125631044444,85293758915,106995074089,64340945835),(17814742537,99367331810,191997359377,217586558902,0),(9415614060,109546547502,233761021991,256689360022,0),(10162891718,119463349803,291224555998,308360041050,0)]
def unit(x):return (1-x*x)/(1+x*x),2*x/(1+x*x)
q=1-p;score=u*b+p
for one in masses:
 m,r,w,a,n=(B(Q(i,10**12)) for i in one)
 co,si=unit(a);cw,sw=unit(w)
 q=q-m*(1+r+n);score=score+m*(co*cw+si*sw+r*(co+si)+n*(co*co-si*si))
 assert sw/u>'.11975238'
assert q>0
be=2*(score+q)/(1+b);bc=2*u-1/(2*B('.6615804996'))
assert be>'2.07263217770165363194' and be<'2.07263217770165363195'
assert bc<'2.07266119708916'
print('ex, crossing',show(be,35),show(bc,35))
print('max gap',show((bc-be)/(2*(2*u-be))))
old=207266125466431-207261682935828;new=207266119708916-207263217770165
print('width in 1e-14',old,new,'reduction %',show(B(100)-B(100)*new/old,18))
# Verify scalar budget for the tangent with outward dyadics
l=B('.81');c=1-1/u;d0=B('.290645');N=B('1.51153');base=B('.003831')
assert d0+d0/(2*l*c)-(1-l/2)*N<base and 1/(4*l*c)>'1.05'
assert d0/c-l*l*N<'.0008'
g=B('5.51');P=(d0-B('.131')*N+B('.06')*B('.0008')+g*base)/(1-1/(2*g)-1/(8*(B('1.05')*g-B('.25'))))
assert P<'.1284'
cost=B('1.532')+3*(sq(84*B('.1284'))+sq(144*pi/42))*(sq(84*B('.1284'))+sq(144*pi/42))
print('weighted root, final mass ceiling',show(P),show(cost))
assert cost<'130.873'
