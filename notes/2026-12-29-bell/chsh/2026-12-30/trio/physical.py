"""Independent physical stress tests. Numerical, separate from both integer proofs."""
from math import *
import numpy as np
rng=np.random.default_rng(128763)
assert __debug__
I=np.eye(2);Z=np.diag([1.,-1.]);X=np.array([[0.,1.],[1.,0.]])
def ket(a):return np.array([cos(a/2),sin(a/2)])
def obs(a):return cos(a)*Z+sin(a)*X
def op(A,B):return np.kron(Z,Z+B)+np.kron(A,Z-B)
def proj(p):return np.outer(p,p.conj())
def psi(a):return (cos(a/2)*Z+sin(a/2)*X).reshape(-1)/sqrt(2)
T=proj(I.reshape(-1)/sqrt(2))
def rand(d):
 z=rng.normal(size=d)+1j*rng.normal(size=d);return z/np.linalg.norm(z)
def cp(n):
 z=rng.normal(size=(2*n,2))+1j*rng.normal(size=(2*n,2))
 return np.linalg.qr(z)[0].reshape(n,2,2)
def out(c,x):return np.einsum('iab,bc,idc->ad',c,x,c.conj())
def bell(c,d,z):
 k=np.einsum('iab,jcd->ijacbd',c,d).reshape(-1,4,4)
 return np.einsum('ab,ibc,cd,iad->',T,k,z,k.conj()).real
def product(x,y):return np.trace(T@np.kron(x,y)).real
r=.7577071117595260;y=2.0207148567620465
A=acos((2-r*y)/(y-2*r));B=acos((4-y-2*r)/(y-2*r));L=2*(y-2*r)
w=2*sqrt(2-r*r);theta=acos(2*cos(A)/w);s=2*A+B
phi=atan2(L*sin(A),8-L*cos(A))
z=atan2(w*sin(theta),w*cos(theta)-L/2)
rho=A+phi;m=rho+B/2
U=2*sin(z)/sin(rho);V=2*sin(z)/sin(B);q=cos(z)-U*(1-cos(rho))-V*(1-cos(B))/2
assert abs(s+theta-acos(2*(1-r-r*r)/w))<1e-13
WC=op(obs(acos(-r)),obs(acos(-r)))
con=proj(psi(s+z))+q*proj(np.array([0,1,-1,0])/sqrt(2));pole=proj(ket(-phi))
weight=1+q+2*U+V
value=(np.trace(WC@con)+4*U*cos(phi)+2*V)/weight
assert abs(value-y)<1e-14
def gain(c,d,f,h):
 v=bell(c,d,con)+U*(product(out(c,pole),h)+product(f,out(d,pole)))+V*product(f,h)
 return v/weight-.5
ref0=np.array([I]);ref1=np.array([obs(s/2)])
p=proj(ket(s-A));pp=proj(ket(A))
assert abs(gain(ref0,ref1,p,pp))<1e-14
assert abs(gain(np.array([[[1,0],[0,0]],[[0,1],[0,0]]]),np.array([[[1,0],[0,0]],[[0,1],[0,0]]]),proj(ket(0)),proj(ket(0))))<1e-14
print('B. Actual 9-dimensional realization, score',value,'both exact contact strategies checked.',flush=True)
best=-1
for i in range(6000):
 if i%2:
    u=10**rng.uniform(-5,-.35)
    def perturb(k):
        a,b=cos(u),sin(u)*np.exp(1j*6*rng.random())
        v=np.array([[a,b],[-b.conjugate(),a]])
        return (v@k).reshape(1,2,2)
    c,d=perturb(I),perturb(obs(s/2))
    f,h=proj(ket(s-A+rng.normal()*u)),proj(ket(A+rng.normal()*u))
 else:
    c,d=cp(rng.integers(1,5)),cp(rng.integers(1,5));f,h=proj(rand(2)),proj(rand(2))
 g=gain(c,d,f,h)
 assert g<1.e-12
 best=max(g,best)
print('B. 6000 complex or near-contact channels. Maximum sampled excess',best,flush=True)
def calc(a,b):
 W=op(obs(a),obs(b));r=sqrt(max(0,1-sin(a)*sin(b)))
 chi=atan2(sin(a)*(1-cos(b))+sin(b)*(1-cos(a)),1+cos(a)+cos(b)-cos(a+b))
 if 2*sqrt(2-r*r)<=y:return
 A=acos((2-r*y)/(y-2*r));B=acos((4-y-2*r)/(y-2*r));L=2*(y-2*r)
 theta=acos(cos(A)/sqrt(2-r*r))
 s=max(0,chi-theta);a0=min(A,s/2)
 assert 0<=s-2*a0<=B+1.e-12
 assert np.linalg.eigvalsh(W-L*(proj(psi(s))-np.eye(4)/2))[-1]<y+2.e-12
 assert np.linalg.eigvalsh(2*Z-L*(proj(ket(a0))-I)/2)[-1]<y+2.e-12
 assert 2+L*(1-cos(s-2*a0))/4<y+2.e-12
for i in range(4000):calc(*rng.uniform(0,pi,2))
for k0 in range(-500,501):calc(acos(-r)+k0/5000,acos(-r)+k0/5000)
print('B. 5001 angle pairs, including the critical row. All signs passed.',flush=True)
for i in range(4500):
 a,b=rng.uniform(0,pi/2,2)
 c=cos(b);t=sin(b)*sin(2*a);v=sin(b)*cos(2*a);d=c*(1+2*c)
 S=1+sqrt(2)
 W=np.kron(Z,2*c*Z)+np.kron(obs(2*a),2*sin(b)*X)
 if 4*c*t<=1:Ks=[(sqrt(S*d)*t,sqrt(S/d)*c,-v*sqrt(S/d)*c/(1+c))]
 elif 2*c*t>=.66:Ks=[(1,1,0)]
 else:Ks=[(.815,.815,0),(.72,.93,-copysign(.235,v)),(.82,.975,-copysign(.123,v))]
 best=-10
 for x,y0,h in Ks:
    k=np.array([[x,h],[0,y0]])
    assert np.linalg.norm(k,2)<=1+1e-14
    kk=np.kron(k,I)
    D=kk.T@(T-np.eye(4)/2)@kk-S/4*(W-2*np.eye(4))
    best=max(best,np.linalg.eigvalsh(D)[0])
 assert best>=-1.e-12
print('A. 4500 realizations directly from the target and the filter matrices passed.')

