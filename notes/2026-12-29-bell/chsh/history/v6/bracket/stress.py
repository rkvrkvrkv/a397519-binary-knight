"""Numerical stress only. Compare the total pre-extraction Bell overlap
calculated on all 61 components to the large-order unsquared scalar bound.
No code from the certification programs. NumPy and SciPy required.
"""
from pathlib import Path
from scipy.spatial.transform import Rotation
import numpy as np,json
np.seterr(invalid='raise',divide='raise')
raw=json.loads((Path(__file__).resolve().parent/'witness.json').read_text())
p,b,m1,m2,r1,r2,z1,z2,v1,v2,n,n2=np.array(raw['params'])*1e-12
E=m1*r1+m2*r2
q=1-p-m1-m2-E-m1*n
grid=np.array(raw['grid'])*1e-12
rng=np.random.default_rng(150432)
R=1/np.sqrt(2.)
O=np.array([[R,R,0],[R,-R,0],[0,0,1.]])
H=np.array([[1,1],[1,-1]])
def references(x,k,shape=True):
    v=(1 if shape else 3)+k
    v0=np.interp(x,grid[:,0],grid[:,v])
    if k:return v0
    h=grid[:,0]
    y=np.interp(.848,h,grid[:,v])
    z=np.clip((h-.848)/.102,0,1)
    w=np.where(h<=.848,grid[:,v],y+(1-y)*z*(1+.026*(1-z)**4+.15*z*(1-z)))
    if shape:w+=.25*np.maximum(.6-h,0)/.126
    return np.interp(x,h,w)
def dot(u,v):return np.sum((u@O)*v,axis=-1)
def sq(v):return np.sum(v*v,axis=-1)
def run(B,magnitude):
    X=rng.uniform(.4741,.999,B)
    X[:len(grid)]=grid[:,0]
    def noise(*args):
        return magnitude*rng.normal(size=(B,*args))
    def rotation(*args):
        return Rotation.from_rotvec(noise(*args,3).reshape(-1,3)).as_matrix().reshape(B,*args,3,3)
    S=np.stack([references(X,k) for k in (0,0,1,1)],axis=-1)[:,None,:]
    T=np.stack([references(X,k,False) for k in (0,0,1,1)],axis=-1)[:,None,:]
    s=np.clip(S+noise(2,4),0.,1.)
    t=np.clip(T+noise(2,4),0.,1.)
    s=np.concatenate((np.clip(1-abs(noise(2,1)),.89,1),s),axis=-1)
    t=np.concatenate((np.clip(1-abs(noise(2,1)),.89,1),t),axis=-1)
    swap=(np.arange(5)%2==0)
    sigma=np.stack([np.where(swap,t,s),np.where(swap,s,t),s*t],axis=-1)
    A=rotation(2,5)
    N=(A*sigma[...,None,:])@rotation(2,5)
    d=A[...,2]*np.sqrt((1-s*s)*(1-t*t))[...,None]
    F=np.zeros((B,2,2,2,3))
    for i in range(2):
        F[:,:,i,0,i]=-X[:,None]
        F[:,:,i,1,i]=X[:,None]
    F[...,2]=np.sqrt(1-X*X)[:,None,None,None]
    F+=noise(2,2,2,3)
    F/=np.sqrt(sq(F))[...,None]
    # Actual output of every component. Total is (1+b)(4F-2).
    res=b*(dot(d[:,0,0],d[:,1,0])+np.sum((O@N[:,0,0]@O)*N[:,1,0],axis=(-1,-2))-1)
    for i in range(2):
        for j in range(2):
            for f in range(2):
                res+=p/8*(dot(F[:,0,i,f],F[:,1,j,f if H[i,j]>0 else 1-f])-1)
            res+=m1*n/4*(dot(d[:,0,i+1],d[:,1,j+1])-1+
                        H[i,j]*dot(N[:,0,i+1,:,i],N[:,1,j+1,:,j])-
                        H[1-i,1-j]*dot(N[:,0,i+1,:,1-i],N[:,1,j+1,:,1-j])-
                        dot(N[:,0,i+1,:,2],N[:,1,j+1,:,2]))
    for j in range(2):
        for f in range(2):
            y=2*f-1
            central=d[:,:,0]+y*(N[:,:,0]@O[:,j])
            res+=q/4*(dot(F[:,::-1,j,f],central)-1).mean(axis=1)
            for k,(z,m) in enumerate([(z1,m1),(z2,m2)]):
                w=2*np.arctan(z)
                for i in range(2):
                    h=1+2*k+i
                    mid=d[:,:,h]+y*(np.cos(w)*H[j,i]*N[:,:,h,:,i]+np.sin(w)*H[j,1-i]*N[:,:,h,:,1-i])
                    res+=m/8*(dot(F[:,::-1,j,f],mid)-1).mean(axis=1)
        for k,mr in enumerate([m1*r1,m2*r2]):
            h=1+2*k+j
            res+=mr/2*(dot(d[:,::-1,0],d[:,:,h])+np.sum((O@N[:,::-1,0]@O)*N[:,:,h],axis=(-1,-2))-1).mean(axis=1)
    x=np.sqrt(np.mean(sq((F[:,::-1,:,1]-F[:,::-1,:,0])/2),axis=-1))
    mask=(x.min(axis=1)>.474)&((1-np.sqrt(sq(d[:,:,0]))).min(axis=1)>.852**2)
    x=x[mask];res=res[mask]
    if not x.size:return None
    top=2*b-p*(1-R)*x*x+q*(x-1)
    for i,(z,m,r,nu) in enumerate([(z1,m1,r1,n),(z2,m2,r2,0)]):
        C=R*np.cos(2*np.arctan(z));D=R*np.sin(2*np.arctan(z))
        d2=D-(0 if i else .122850)
        mt=0 if i else 2*n*R*1.037+.00067
        my=0 if i else 2*n*1.0363*(1-.066)
        plus=0 if i else 2*n*1.0363*.066*2.5
        rs=references(x,i);rt=references(x,i,False)
        extra=0
        if not i:
            B2=r+x*.122850-2*mt*rt
            C2=r-2*my*rs*rt
            extra=np.maximum(0,my+plus*(1-rs*rt)-mt-(1-R)*n-(x*(1-(m1+m2)/(q-.157))*d2+B2-np.abs(C2))/2)
        for j in range(2):
            h=1+2*i+j
            U=sq(N[mask,:,h,:,j])
            V=sq(N[mask,:,h,:,1-j])
            a=s[mask,:,h]**2;f=t[mask,:,h]**2
            low=np.maximum(np.minimum(a,f),U)
            high=np.minimum(a+f-V,np.maximum(a,f))
            assert np.all(high+1e-10>=low)
            u=high;v=a+f-u
            u=np.clip(u,0,1);v=np.clip(v,0,1)
            S=np.sqrt(u);T=np.sqrt(v)
            rS=rs if i else np.where(x<.84,np.interp(x,grid[:,0],grid[:,1]),rs)
            rT=rt if i else np.where(x<.84,np.interp(x,grid[:,0],grid[:,3]),rt)
            top+=m/2*(np.sqrt(np.maximum(0,(1-x*x)*(1-u)*(1-v)))+
                     x*(C*S+D*T)+r*(S+T+S*T-1)-1-
                     nu*((1-R)*u+(1+R)*v)+
                     x*(m1+m2)/(2*(q-.157))*(C*(S-rS)-d2*(T-rT))**2+
                     mt*(T-rt)**2+my*(S*T-rs*rt)**2+plus*np.maximum(0,S*T-rs*rt)**2+extra*(2-u-v))
    upper=top.mean(axis=1)
    assert (res-upper).max()<2e-11 and upper.max()<1e-11
    return len(res),float(res.max()),float(upper.max()),float((res-upper).max())
if __name__=='__main__':
    print('noise, accepted, maximum actual, maximum scalar, maximum difference')
    for mag in [0,1e-7,1e-5,.001,.01,.03,.1,.3,1,3]:
        print(mag,run(12000,mag),flush=True)

