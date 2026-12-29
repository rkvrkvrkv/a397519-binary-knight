from fractions import Fraction as F
from math import isqrt
from itertools import product
from pathlib import Path
p,b,m,r,n,tw,ta=map(F,('.57534165', '.08900491', '.12329481', '.18347578', '.13281473', '.0892672', '.109707509007'))
q=1-p-m*(1+r+n)
scale=10**13
R=F(isqrt(5*10**27),10**14)
assert 2*R**2<1<2*(R+F(1,10**14))**2
def trig(v):return (1-v*v)/(1+v*v),2*v/(1+v*v)
cw,sw=trig(tw);ca,sa=trig(ta)
g=m*n
beta=2*(2*R*b+p+q+m*(ca*cw+sa*sw+r*(ca+sa)+n*(ca**2-sa**2)))/(1+b)
print('lower score',float(beta))
assert beta>F('2.07271')
def small():
    e=F(1,2)
    R1=R+F(1,10**14)
    C,D=cw*R1,sw*R1
    A=p*(1-R1)+q*(1-e*e)/2+m/2
    B=q+m*r-2*b*e*e
    K=F(1,4)+r*(F(1,2)-e*e)-n*R1
    assert K>0
    a=A-m*(C*C+D*D)/(4*K)
    d=B-m*r*r/(2*K)
    t=q/2+m*r*(C+D)/(4*K)
    print('Schur bounds',float(a),float(d),float(t),float(a*d-t*t))
    assert a>0 and a*d>t*t
small()
# Evaluate cleared polynomial at (-1,0,1) in every coordinate.
values=[]
for raw in product((-1,0,1),repeat=8):
    a,b0=raw[-1],raw[-2]
    x,y,s,S,t,T=raw[-3::-1]
    G,H,v,V,l,L=[1-k*k for k in (x,y,s,S,t,T)]
    d,D=v*l,V*L
    c=b*(2*a*b0+2*a*a*b0*b0-a*a-b0*b0)+p*(G*H-1)
    c+=q*((1-a*a)*H+(1-b0*b0)*G+a*y+b0*x-2)/2
    c+=m*(d*H+D*G-2)/2
    c+=m*r*(d*(1-b0*b0)+D*(1-a*a)+b0*(s+t)+a*(S+T)+b0*b0*s*t+a*a*S*T-2)/2
    c+=g*(d*D-1-s*t*S*T)
    f=p*x*y+g*(s*S-t*T)+m*(y*(cw*s+sw*t)+x*(cw*S+sw*T))/2
    den=2**sum(abs(k) for k in raw[:-2])
    values.append((den*c,den*f))
def bern(z):
    for i in range(8):
        h=3**i
        for base in range(0,len(z),3*h):
            for j in range(base,base+h):
                z[j+h]=2*z[j+h]-(z[j]+z[j+2*h])/2
    return z
c,f=[bern(list(col)) for col in zip(*values)]
out=[-((-(a+v*(R+F(v>0,10**14))))*scale//1) for a,v in zip(c,f)]
assert max(abs(k) for k in out)<2**58
Path('coeffs.txt').write_text('\n'.join(map(str,out))+'\n')
