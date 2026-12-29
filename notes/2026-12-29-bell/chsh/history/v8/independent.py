"""Independent polynomial identity tests for the two mixed-channel certificates.
Rebuild all cleared residuals from direct functions by rational interpolation.
Does not rely on the row/transpose/polynomial routines to construct the reference."""
from fractions import Fraction as F
import numpy as np
from field import verify as v
import connection as g
if not __debug__:raise RuntimeError('Assertions required')
S=10**6
def bern(b,x):
    a=[F(i,S) for i in b]
    while len(a)>1:a=[u*(1-x)+w*x for u,w in zip(a,a[1:])]
    return a[0]
def arrays(center,data,alpha,radius):
    if center:return np.array([[1]],object),np.array([[1,1,0,0,0,0]+[1,1,1,0]*2],object).T
    values=[];nodes=[]
    for j in range(1,59):
        x=F(j,59);t=x/F('2.4142')
        c,s=(1-t*t)/(1+t*t),2*t/(1+t*t)
        p0,p1,q0,q1=map(lambda p:bern(p,x),data)
        d=2*12071*S*(12071**2+(5000*x)**2)*(5000*x)**2*59**57
        for p in (p0,p1,q0,q1):d*=S*S*(1+p*p)
        k,r=bern(alpha,x),bern(radius,x)
        z=[1,c,s,(k-r)*c,r/(1-c),k*c*c/s+r*s]
        for p,q in [(p0,q0),(p1,q1)]:
            a=(1-p*p)/(1+p*p);b=(1-q*q)/(1+q*q)
            z.extend((a,b,a*b,4*p*q/(1+p*p)/(1+q*q)))
        assert all((u*d).denominator==1 for u in z)
        values.append([int(u*d) for u in z])
        nodes.append([j**i*(59-j)**(57-i) for i in range(58)])
    return np.array(nodes,object),np.array(values,object).T
def run(first,second,alpha,radius,weights,make,gap):
    ntests=0
    Y,W=arrays(False,second,alpha,radius)
    outer=np.outer
    for center in [False,True]:
        X,V=arrays(center,first,alpha,radius)
        for e in [1,-1]:
            for xlow in ([True,False] if not center and e==-1 else [True]):
                for ylow in ([False,True] if e==-1 else [True]):
                    forms=make(center,e,xlow,ylow)
                    U=[outer(V[1],W[1 if e==1 else 2]),outer(V[2],W[2 if e==1 else 1])]
                    F0=outer(V[0],W[0])
                    M=[(1871100-S-gap)*2*F0]+[-3742200*u for u in U]
                    for j,weight in zip((6,10),weights):
                        a,b,h,d=V[j:j+4];m,n,k,t=W[j:j+4]
                        M[0]+=weight//2*(F0+outer(d,t)+e*outer(h,k))
                        M[1]+=weight//4*outer(a+b,m+e*n)
                        M[2]+=weight//4*outer(a-b,m-e*n)
                    for left in [True,False]:
                        if left and center:continue
                        A,B,lo=(V,W,ylow) if left else (W,V,xlow)
                        j=1 if left or e==1 else 2
                        f,h=B[1:3] if e==1 else B[2:0:-1]
                        r=A[4]
                        def pair(a,b):return outer(a,b) if left else outer(b,a)
                        plus=465400*B[0]-S*f if lo and e==-1 else 0*f
                        minus=465400*B[0]+S*f
                        M[0]+=pair(r,plus+minus)
                        M[j]+=2*S*pair(A[3],f)+pair(r,plus-minus)
                        M[3-j]-=2*S*pair(A[5],h)
                    for form,expected in zip(forms,M):
                        actual=X@v.tensor(form)@Y.T
                        assert (actual==expected).all(),(e,xlow,ylow)
                        ntests+=1
    print('PASS direct tensor interpolation',ntests,'residual components, up to 58 x 58 nodes')
if __name__=='__main__':
    run(g.a,g.b,g.alpha,g.radius,g.weights,g.parts,g.gap)
    run(v.params,v.params,v.alpha,v.radius,[500000,500000],v.parts,3)