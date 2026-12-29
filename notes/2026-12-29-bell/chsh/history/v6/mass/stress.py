"""Independent numerical falsification attempts on the amplification inequality.
Compute the top expectation over Bell input correlations via signed SVD.
Use the actual derivative of four times the generator, not the proof estimates.
This finite test proves no universal statement. NumPy and SciPy required.
"""
import numpy as np
from scipy.spatial.transform import Rotation
rng=np.random.default_rng(128551)
n=12000
def frame():
    return Rotation.random(n, random_state=rng).as_matrix()
def twist(a,h):
    return Rotation.from_rotvec(rng.normal(size=(n,3))*h).as_matrix()@a
def array(s,t,A,B):
    d=np.sqrt((1-s*s)*(1-t*t))
    dd=-(s*s*(1-t*t)+t*t*(1-s*s))/d
    u=A[:,:,2]
    diag=np.column_stack((s,t,s*t))
    return (u*d[:,None],u*dd[:,None],(A*diag[:,None])@B,(A*(diag*[1,1,2])[:,None])@B)
def product(a,b):return a.swapaxes(-1,-2)@b
def calc(X,Y):
    x,dx,m,dm=X
    y,dy,o,do=Y
    # Bell output coordinate O chosen as diag(1,-1,1), with the second
    # list in independent proper frames.
    O=np.diag([1.,-1.,1.])
    # Compute 4H - Hdot in units of 4*(overlap - 1/2).
    c=(4*x-dx)*(y@O)-x*(dy@O)
    L=product(4*m-dm,O@o)-product(m,O@do)
    sv=np.linalg.svd(L,compute_uv=False)
    return (c.sum(axis=1)-4)+sv[:,0]+sv[:,1]-np.sign(np.linalg.det(L))*sv[:,2]
def sample():
    s=rng.uniform(0,2**-.5,n)
    t=rng.random(n)*np.minimum(s,np.sqrt(np.maximum(0,1-.5/(1-s*s))))
    return s,t,frame(),frame()
for h in (None,1.,.1,.01,.001,1e-4,1e-5,1e-6,1e-8,0.):
    s,t,A,B=sample()
    X=array(s,t,A,B)
    if h is None:Y=array(*sample())
    else:
        u=np.clip(s+h*rng.normal(size=n),0,2**-.5)
        v=np.clip(t+h*rng.normal(size=n),0,np.sqrt(np.maximum(0,1-.5/(1-u*u))))
        O=np.diag([1.,-1.,1.])
        Y=array(u,v,twist(O@A@O,h),twist(O@B@O,h))
    top=calc(X,Y).max()
    print("scale",h,"max signed violation",top)
    assert top<3e-13
# Can the test detect a genuine failure past the cutoff?
A=np.broadcast_to(np.eye(3),(n,3,3))
s=np.full(n,.8)
v=calc(array(s,s*0,A,A),array(s+.001,s*0,A,A))
print("off-domain positive control",v[0])
assert v.min()>1e-8

