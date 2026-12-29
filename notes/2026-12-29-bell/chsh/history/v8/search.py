"""Recovered certificate-design objective. This is diagnostic work, not the proof.
By default inspect the saved cut certificate on a grid.
With --fit take projected L-BFGS steps in the Bernstein controls.
EXACT TESTS in connection.py / field/verify.py take precedence over this program.
"""
import numpy as np
from math import comb
import sys
import connection as g
from field import verify as v
def basis(x,n):
    return np.array([comb(n,i)*x**i*(1-x)**(n-i) for i in range(n+1)])
def build(n):
    z=np.unique(np.r_[np.linspace(0,1,n),.0004,.001,.012,.05,.596,.596001,.999,.995])
    i,j=np.indices((len(z),len(z))); i=i[:,1:].ravel(); j=j[:,1:].ravel()
    e=np.repeat([1,-1],len(i));i,j=np.tile(i,2),np.tile(j,2)
    B4=basis(z,4); B6=basis(z,6);B4[:,0]=0;B6[:,0]=0
    ang=2*np.arctan(z/2.4142);c,s=np.cos(ang),np.sin(ang)
    U=np.array([0*c[i],c[i]*np.where(e>0,c[j],s[j]),s[i]*np.where(e>0,s[j],c[j])])
    def adjustment(p,q,right):
        f=np.where(e>0,c[q],s[q]);h=np.where(e>0,s[q],c[q]);u=c[p];t=np.where(p==0,1.,s[p])
        hi=.4654+f;lo=np.where((e<0)&(z[q]<=.596),.4654-f,0.)
        den=np.where(p==0,1.,1-u)
        A=np.array([0*u,-u*f,u*u*h/t]);D=np.array([-(hi+lo)/2,u*f*den+(hi-lo)/2,t*h*den])/den
        if not right:return A,D
        return [np.array([r[0],np.where(e>0,r[1],r[2]),np.where(e>0,r[2],r[1])]) for r in (A,D)]
    A,P=adjustment(i,j,False);C,D=adjustment(j,i,True)
    def loss(params,report=False,margin=.00025):
        a,b=params[:10].reshape(2,5)@B4
        M=1.87110*U+A*a[i]+P*b[i]+C*a[j]+D*b[j]
        M[0]+=1-1.8711
        L=params[10:-1].reshape(8,7)@B6
        F=(1-L*L)/(1+L*L);S=2*L/(1+L*L)
        for k,r in enumerate([params[-1],1-params[-1]]):
            x,y,g,h=[F[k+2*o,ind] for o,ind in enumerate([i,i,j,j])]
            tr=S[k,i]*S[k+2,i]*S[k+4,j]*S[k+6,j]
            M[0]-=r*(1+e*x*y*g*h+tr)/4
            M[1]-=r*(x+y)*(g+e*h)/8
            M[2]-=r*(x-y)*(g-e*h)/8
        w=M[0]+np.hypot(*M[1:])
        if report:
            p=w.argmax()
            print('largest raw excess',w[p],'point',z[i[p]],z[j[p]],e[p])
        return np.sum(np.maximum(w+margin,0)**2)
    return loss
if __name__=='__main__':
    new=np.r_[g.alpha,g.radius,np.ravel(g.a),np.ravel(g.b),g.weights[0]]/1e6
    init=np.r_[v.alpha,v.radius,np.ravel(v.params),np.ravel(v.params),5e5]/1e6
    objective=build(70)
    for name,p in [('symmetric start',init),('asymmetric solution',new),('same controls, half weights',np.r_[new[:-1],.5])]:
        print(name)
        objective(p,True)
    if '--fit' in sys.argv:
        from scipy.optimize import minimize
        res=minimize(build(27),new,method='L-BFGS-B',bounds=[(-2.,2.)]*5+[(0.,2.)]*5+[(0.,1.)]*56+[(.1,.9)],options={'maxiter':30,'ftol':1e-16})
        print('candidate',res.x.tolist())
        objective(res.x,True)
