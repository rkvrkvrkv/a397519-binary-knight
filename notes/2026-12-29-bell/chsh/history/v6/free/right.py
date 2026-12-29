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
assert beta>F('2.07269')
def small():
    e=F(1,2)
    R1=R+F(1,10**14)
    C,D=cw*R1,sw*R1
    A=p*(1-R1)+q*(1-e*e)/2+m/2
    B=q+m*r-2*b*e*e
    K=F(1,4)+r*(F(1,2)-F(71,100))-n*R1
    assert K>0
    a=A-m*(C*C+D*D)/(4*K)
    d=B-m*r*r/(2*K)
    t=q/2+m*r*(C+D)/(4*K)
    print('Schur bounds',float(a),float(d),float(t),float(a*d-t*t))
    assert a>0 and a*d>t*t
small()
assert q>0 and q>F(7,10)*(q+m*(cw+sw)*(R+F(1,10**14)))
def bern(z):
    for i in range(8):
        h=3**i
        for base in range(0,len(z),3*h):
            for j in range(base,base+h):
                z[j+h]=2*z[j+h]-(z[j]+z[j+2*h])/2
    return z
def gen(eps,h,j):
    values=[]
    for raw in product((F(0),F(1,2),F(1)),repeat=8):
        a,b0=raw[-1],raw[-2]
        x,y,s,S,t,T=[2*k/(1+k*k) for k in raw[-3::-1]]
        G,H,v,V,l,L=[(1-k*k)/(1+k*k) for k in raw[-3::-1]]
        d,D=v*l,V*L
        c=b*(2*a*b0+2*a*a*b0*b0-a*a-b0*b0)+p*(G*H-1)
        c+=q*((1-a*a)*H+(1-b0*b0)*G+a*y+b0*x-2)/2
        c+=m*(d*H+D*G-2)/2
        if eps==1:u=b0*(s+t)+b0*b0*s*t
        elif h:u=h*(s-t)*b0+s*t*(1-2*b0)
        else:u=s*t
        c+=m*r*(d*(1-b0*b0)+D*(1-a*a)+u+a*(S+T)+a*a*S*T-2)/2
        c+=g*(d*D-1-eps*s*t*S*T)
        f=p*x*y+g*(h if eps==1 else 1)*(s*S-eps*t*T)+m*(y*j*(cw*s+eps*sw*t)+x*(cw*S+sw*T))/2
        if h==0:f-=m*F(7,10)*b0*x*(cw*S+sw*T)/2
        den=F(1)
        for k in raw[:-2]:den*=1+k*k
        values.append((den*c,den*f))
    c,f=[bern(list(col)) for col in zip(*values)]
    out=[-((-(a+v*(R+F(v>0,10**14))))*scale//1) for a,v in zip(c,f)]
    assert max(abs(k) for k in out)<2**58
    return out
import subprocess, tempfile
if not __debug__:raise RuntimeError('Assertions required')
with tempfile.TemporaryDirectory() as td:
    dest=Path(td)/'tensor'
    subprocess.run(['g++','-std=c++17','-O3',str(Path(__file__).with_name('tensor.cpp')),'-o',str(dest)],check=True)
    for eps,h,j in [(1,1,1),(1,-1,1)]+[(-1,h,j) for h in (1,0,-1) for j in (1,-1)]:
        print('eps h j',eps,h,j,flush=True)
        a=gen(eps,h,j)
        f=Path(td)/'poly.txt'
        f.write_text('\n'.join(map(str,a))+'\n')
        subprocess.run([str(dest),str(f)],check=True)
