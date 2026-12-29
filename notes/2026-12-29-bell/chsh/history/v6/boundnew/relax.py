from scipy.optimize import minimize
import numpy as np
R=1/np.sqrt(2)
c=1-R
def score(y,z):
 p,b,m,r,w,a,n=z
 q=1-p-m*(1+r+n)
 C=R*np.cos(w);D=R*np.sin(w)
 x,s,t=np.cos(y).reshape(3,2)
 u,v,l=np.sin(y).reshape(3,2)
 h=v*l;g=s*t
 f=x[::-1]*(C*s+D*t)+u[::-1]*h+r*(s+t+g-1)-1
 return 2*b+p*(R*x.prod()+u.prod()-1)+q*(np.mean(x)-1)+m*(np.mean(f)+n*(R*s.prod()-R*t.prod()-g.prod()+h.prod()-1))
def bet(z):
 p,b,m,r,w,a,n=z
 q=1-p-m*(1+r+n)
 return 2*(np.sqrt(2)*b+p+q+m*(np.cos(a-w)+r*(np.cos(a)+np.sin(a))+n*np.cos(2*a)))/(1+b)
def test(z):
 print('beta',bet(z),'data',z)
 hits=set()
 for i in range(60):
    res=minimize(lambda y:-score(y,z),np.random.uniform(0,2.5,6),bounds=[(0,np.pi)]*6,method='L-BFGS-B',options={'ftol':1.e-13,'gtol':1.e-9})
    if round(-res.fun,7) in hits:continue
    hits.add(round(-res.fun,7))
    print('gain',round(-res.fun,9),'corrected',bet(np.array(z)+np.r_[0,res.fun*.5,0,0,0,0,0]),'args',np.round(np.cos(res.x),5))
if __name__=='__main__':
 test([.5655344559,.0879512838,.1303143528,.2015204042,2*np.arctan(.09340696),.211,.155])
