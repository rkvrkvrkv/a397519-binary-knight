"""Cross-check by direct rational evaluation and tensor Lagrange interpolation.
No NumPy, external input or imports from check.py. Run with standard Python 3.10+.
"""
from fractions import Fraction as R
from functools import lru_cache
from math import comb, lcm
if not __debug__: raise RuntimeError("Enable assertions")

def blend(v,coeffs):
    a=[R(c,10**5) for c in coeffs]
    while len(a)>1:
        a=[(1-v)*x+v*y for x,y in zip(a,a[1:])]
    return a[0]

@lru_cache(None)
def terms(v):
    u=v/R("2.4142")
    co,si=(1-u*u)/(1+u*u),2*u/(1+u*u)
    r=(1-v)/(1+R(".1716")*v)
    f=1-((1-r)**2/(1+r*r))**2
    alpha=blend(v,[62493,60899,14111,9579,-29132,-1541])
    weight=blend(v,[32793,28462,0,0,0,0])
    # degree 8 clears all terms, including cotangent times cosine.
    clear=(1+u*u)*((1+R(".1716")*v)**2+(1-v)**2)**2
    if v!=0:clear*=u**2
    return co,si,f,alpha,weight,clear

def value(v,w,sector):
    c,s,g,alpha,weight,H=terms(v)
    d,b,h,beta,weight2,G=terms(w)
    # First build the normalized score and extraction effect as triples.
    U=[R(0), c*d if sector==1 else c*b, s*b if sector==1 else s*d]
    Z,X=1+sector*g*h,g+sector*h
    K=[R(1,4)*(1+sector*g*h),(Z+X)/8,(Z-X)/8]
    ones=[1,0,0]
    residual=[R(".708")*e+R(41,40)*(k-e+R("1.957")*(e-u))-u
              for u,k,e in zip(U,K,ones)]
    # Apply the two row modifications separately.
    for p,q,first in [(v,w,True),(w,v,False)]:
        if p==0:continue
        C,S,_,a,r,_=terms(p)
        A,B=terms(q)[:2]
        if sector<0:A,B=B,A
        j,k=(1,2) if sector==1 or first else (2,1)
        derivative=[R(0)]*3
        derivative[j],derivative[k]=-S*A,C*B
        eta=R(".46540")
        positive=eta-A if sector<0 and q<=R(".596") else R(0)
        negative=eta+A
        assert positive>=0
        J=[(positive+negative)/2,R(0),R(0)]
        J[j]=(positive-negative)/2
        for i in range(3):
            residual[i]-=a*C/S*derivative[i]+r*(U[i]-J[i]/(1-C))
    h,z,x=[component*H*G for component in residual]
    return h,h*h-z*z-x*x

@lru_cache(None)
def interp(n):
    # Nodes (i+1)/(n+1) for i in 0..n in each local subinterval.
    # Lagrange basis in monomials t^k(1-t)^(n-k), scaled by n!.
    data=[]
    for i in range(n+1):
        poly=[(-1)**(n-i)*comb(n,i)]
        for j in range(n+1):
            if j==i: continue
            # (n+1)t - (j+1) written as -(j+1)(1-t)+(n-j)t
            poly=[-(j+1)*x+(n-j)*y for x,y in zip(poly+[0],[0]+poly)]
        data.append(poly)
    return list(zip(*data))
def transform(rows):
    basis=interp(len(rows)-1)
    cols=list(zip(*rows))
    return [[sum(x*y for x,y in zip(coef,col)) for col in cols] for coef in basis]
def boxes(sec):
    if sec==1:
        return [(R(i,3),R(i+1,3)) for i in range(3)]
    return [(R(0),R(".596")),(R(".596"),R(1))]
def grid(interval):
    if interval is None:return [R(0)]
    a,b=interval
    return [a+(b-a)*R(i,31) for i in range(1,32)]
def check():
    count=0
    for sec in [1,-1]:
        for first in [None]+boxes(sec):
            for second in boxes(sec):
                # Degrees are at most 8+5 in each variable for each triple,
                # hence at most 26 for the determinant. Use degree 30 for both.
                vals=[[value(v,w,sec) for w in grid(second)] for v in grid(first)]
                for k in [0,1]:
                    den=lcm(*(entry[k].denominator for row in vals for entry in row))
                    M=[[int(entry[k]*den) for entry in row] for row in vals]
                    B=transform(list(zip(*transform(M))))
                    assert all(min(row)>=0 for row in B),(sec,first,second,k)
                    count+=1
                print('pass',sec,first,second)
    print("Independent tensor interpolation passed",count,"polynomial tests")
if __name__=="__main__":check()
