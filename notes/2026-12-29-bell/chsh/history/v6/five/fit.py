import os
os.environ['OPENBLAS_NUM_THREADS']='1'
import numpy as np
from scipy.optimize import minimize
Q=np.sqrt(2); L=np.pi/4;T=Q-1
X=np.array([[0,1],[1,0]]);Z=np.diag([1,-1]);Y=np.array([[0,-1j],[1j,0]])
F=[X,Z,Y,np.eye(2)];G=np.array([[np.kron(i,j).real for j in F] for i in F])
def trig(t):return (1-t*t)/(1+t*t),2*t/(1+t*t)
def init(n,mn=.6):
 global x,y,s,c,C,S,a,b
 x=np.r_[np.linspace(0,1,n+1),np.linspace(1,mn,max(3,n//2+1))[1:]]
 a=2*np.arctan(T*x); a[n+1:]=2*L-a[n+1:]
 x[n+1:]=2-x[n+1:];x=x[:,None]
 y=np.linspace(0,1,n+1)[None,:]
 b=2*np.arctan(T*y)
 c,s=np.cos(a[:,None]),np.sin(a[:,None]);C,S=np.cos(b),np.sin(b)
def vals(z):
 k=z[0]; h=4*k*2.0726-1
 D=z[1:].reshape(5,-1)
 f=lambda x,i:np.polynomial.polynomial.polyval(x,D[i])
 # A linear diag P, P*R, R, shift A Z
 P,p=trig((1-x)*f(x,0));R,r=trig((1-x)*f(x,1))
 A=p*r
 # B diag B, B*H, H, shift -sin*D, cos*D
 B,b=trig((1-y)*f(y,2));H,u=trig((1-y)*f(y,3));d=b*u
 g,t=trig((1-y)*f(y,4));w=(g+t)/Q;v=(g-t)/Q # w = cos gamma
 # scalar +
 flag=h+d*w-np.hypot(v*B-8*k*C,w*B*H-8*k*S)
 # Alice qubits
 U=h+A*d*w
 M=U[...,None,None]*np.eye(4)
 for piece,i,j in [(P*w*B-8*k*c*C,0,0),(P*v*B*H-8*k*c*S,0,1),(P*R*v*B-8*k*s*C,1,0),(-P*R*w*B*H+8*k*s*S,1,1),(R*H,2,2),(-P*v*d,0,3),(P*R*w*d,1,3),(A*v*B,3,0),(-A*w*B*H,3,1)]:M+=piece[...,None,None]*G[i,j]
 return np.r_[flag,np.linalg.eigvalsh(M)[...,0]]
if __name__=='__main__':
 z=np.r_[.65,.18,0,1.,-.7,.17,0,1.,-.7,.09,0]
 for n,degree in [(7,2),(9,3),(14,3),(16,4)]:
    init(n)
    if degree*5+1>len(z): z=np.r_[z[0],np.c_[z[1:].reshape(5,-1),np.zeros(5)].ravel()]
    res=minimize(lambda s:-s[-1],np.r_[z,vals(z).min()],method='SLSQP',constraints=[dict(type='ineq',fun=lambda s:vals(s[:-1]).ravel()-s[-1])],options={'ftol':1e-8,'maxiter':80})
    z=res.x[:-1];init(80);a0=vals(z);print(n,res.success,res.fun,a0.min(),np.unravel_index(a0.argmin(),a0.shape),z,flush=True)
    np.save('fit'+str(n),z)
