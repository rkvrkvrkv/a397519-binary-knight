"""Optional dense Pauli-matrix checks of the individual deterministic formula.
Includes one-body terms, all quadrants, and a comparison with cap_exact.block.
Floating point diagnostics do not enter any proofs."""
import numpy as np
from itertools import product
from cap_exact import block
Q=np.sqrt(2.0)
X=np.array([[0,1],[1,0]],complex)
Z=np.diag([1.,-1.]).astype(complex);Y=-1j*Z@X
I=np.eye(2)
P=[X,Z,Y]
L=np.array([[1.,1],[1,-1]])/Q
K=np.kron
O=np.zeros((3,3));O[:2,:2]=L;O[2,2]=1
def channel(x,j,r):
 a=2*np.arctan((Q-1)*x)
 a=a if not j else np.pi/2-a
 u=r*(1-x*x)*(1-.75*x*x)
 v=(1-x)/(1+1.02*x+.16*x*x+2*x**3-x**4)
 s=(1-u*u)/(1+u*u);d=(1-v*v)/(1+v*v)
 h=4*u*v/(1+u*u)/(1+v*v)
 B,C=np.cos(a)*X,np.sin(a)*Z
 return B+C,B-C,[(s,d)[j]*X,(d,s)[j]*Z,s*d*Y+h*I]
def evaluate(A,x,y):
 def val(a):return np.polynomial.polynomial.polyval2d(x,y,np.asarray(a,float))
 return val(A[0])+Q*val(A[1])
def scale(x,u,v):
 a=4*v
 b=50+51*x+8*x*x+100*x**3-50*x**4
 return (a*a+(u*(4-7*x*x+3*x**4))**2)*(b*b+(50*(1-x))**2)*(1+((Q-1)*x)**2)
def run():
 rng=np.random.default_rng(42)
 worst=0;n=0
 for u,v in [(3,11),(1,5),(0,1)]:
  r=u/v
  t=(2*r/(1+r*r))**2;k=(2+(1-1/Q)*(1-t))/(8*(Q-1))
  B=list(block(u,v))
  for x,y in np.vstack((rng.random((75,2)),[[0,0],[1,1],[0,1],[1,0]])):
   sc=scale(x,u,v)*scale(y,u,v)*2*(u*u+v*v)**2
   D=[(evaluate(h,x,y)/sc,evaluate(det,x,y)/sc**2) for h,det in B]
   for j,l in product(range(2),repeat=2):
    a,b,p=channel(x,j,r);c,d,q=channel(y,l,r)
    W=K(a,c+d)+K(b,c-d)
    A=(8*Q*k-3)*np.eye(4)+sum(O[i,m]*K(p[i],q[m]) for i,m in product(range(3),repeat=2))-4*k*W
    vals,U=np.linalg.eigh(K(Y,Y))
    for ix,e in enumerate((1,-1)):
     V=U[:,vals*e>0]
     M=V.conj().T@A@V
     assert np.linalg.eigvalsh(M)[0]>-1e-10
     worst=max(worst,abs(np.trace(M)/2-D[ix][0]),abs(np.linalg.det(M)-D[ix][1]))
     n+=1
 assert worst<1e-9
 print('PASS: numerical sanity check only;',n,'sectors, maximum discrepancy',worst)
if __name__=='__main__':run()
