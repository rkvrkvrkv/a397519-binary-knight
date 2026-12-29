"""Independent diagnostic using Pauli Kronecker products, including reflected
branches, actual interpolants, both sign indices and a Choi check. Not a proof."""
from pathlib import Path
import numpy as np,re
text=Path(__file__).with_name('six.tex').read_text()
rows=np.array([list(map(int,t)) for t in re.findall(r'(?m)^([0-8])&(-?\d+)&(-?\d+)&(-?\d+)&(-?\d+)',text)])
assert rows.shape==(9,5) and np.all(rows[:,0]==np.arange(9))
rows=rows[:,1:]/1e7
X=np.array([[0,1],[1,0]]);Z=np.diag([1,-1]);Y=np.array([[0,-1j],[1j,0]])
sigma=np.array([X,Z,Y]); I=np.eye(2);I4=np.eye(4)
O=np.array([[1,1,0],[1,-1,0],[0,0,np.sqrt(2)]])/np.sqrt(2)
V=np.array([[0.,-1,0],[-1,0,0],[0,0,-1.]])
def angle(j,x):
    a,b,c,d=rows[j]
    return 2*np.arctan((1-x)*(a+b*x+c*x*x+d*(max(0.,x-1) if j in (0,1,5,6) else x**3)))
def grid(i,hi,e,bob):
    x=i/414.21356
    if not bob and hi:x=2-x
    j=2*int(bob)+5*int(e!=0)
    u,v=angle(j,x),angle(j+1,x)
    P,R=np.cos(u),np.cos(v);t=np.sin(u)*np.sin(v)
    if e:
        M=np.diag([P,R,P*R]);d=np.array([0.,0.,e*t*(-1 if bob and hi else 1)])
    elif not bob:
        M=np.diag([P,P*R,R]);d=np.array([0.,t,0.])
    else:
        z=angle(4,x);c,s=np.cos(z),np.sin(z)
        G=np.array([[c,-s,0],[s,c,0],[0,0,1.]])
        M=G@np.diag([P,P*R,R]);d=G@np.array([0.,-t,0.])
    if hi and bob:M=V@M@V;d=V@d
    return np.c_[d,M]
def local(a,e,bob):
    hi=a>np.pi/4
    t=np.pi/2-a if hi else a
    g=np.r_[np.arange(248 if hi and not bob else 0,415,4),415]
    ang=2*np.arctan(g/1000)
    i=min(len(g)-2,max(0,np.searchsorted(ang,t)-1))
    w=np.sin([ang[i+1]-t,t-ang[i]])
    C=(w[0]*grid(g[i],hi,e,bob)+w[1]*grid(g[i+1],hi,e,bob))/sum(w)
    M=np.einsum('ij,jkl->ikl',C,np.array([I,X,Z,Y]))
    J=I4+sum(np.kron(s,m.T) for s,m in zip(sigma,M))
    assert np.linalg.eigvalsh(J).min()>-1e-12
    return M
def test(a,b):
    f=2*np.arctan(.6541622)
    k=.6602008
    lam=1.6800346**2/(1+1.6800346**2)
    A=[np.cos(a)*X+e*np.sin(a)*Z for e in [1,-1]]
    B=[np.cos(b)*X+e*np.sin(b)*Z for e in [1,-1]]
    W=np.kron(A[0],B[0]+B[1])+np.kron(A[1],B[0]-B[1])
    T=(4*k*2.0726-1)*I4-4*k*W
    L=(4*k*2.0726-1)*I-8*k*B[1]
    for e,w in [(0,lam),(-1,(1-lam)/2),(1,(1-lam)/2)]:
        M=local(a,e,False);N=local(b,e,True)
        flag=np.array([0.,np.cos(f),e*np.sin(f)]) if e else np.array([0.,1.,0.])
        T=T+w*sum(O[i,j]*np.kron(M[i],N[j]) for i in range(3) for j in range(3))
        L=L+w*np.einsum('i,ijk->jk',flag@O,N)
    return [np.linalg.eigvalsh(v)[0] for v in [T,L]]
rng=np.random.default_rng(5157)
a0=np.pi/2-2*np.arctan(.6*(np.sqrt(2)-1))
pairs=[(a,b) for a in [0,a0,np.pi/4,.08,.12,.566] for b in [0,.02,np.pi/4,np.pi/2-.02,np.pi/2]]
pairs+=list(rng.random((1800,2))*[a0,np.pi/2])
vals=np.array([test(a,b) for a,b in pairs])
print(len(pairs),'pairs, Pauli/Choi diagnostic only, smallest eigenvalues',vals.min(axis=0))
assert vals.min()>.0028
