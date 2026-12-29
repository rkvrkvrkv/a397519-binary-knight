"""An alternative cone-tree traversal. Does not use any code from the audit."""
from functools import lru_cache
from math import comb
import numpy as np
def arr(v):return np.array(v,dtype=object)
def positive(a,b):
    if b<0:return a>0 and a*a>=2*b*b
    return a>=0 or 2*b*b>=a*a
def cone(h,i,z,j,x,k):
    return positive(h,i) and positive(h*h-z*z-x*x+2*(i*i-j*j-k*k),h*i*2-z*j*2-x*k*2)
@lru_cache(None)
def power(m):
    return arr([[comb(m-i,j-i) if i<=j else 0 for i in range(m+1)] for j in range(m+1)])
@lru_cache(None)
def down(m):
    return power(m)*arr([2**(m-k) for k in range(m+1)])[:,None]
def tree(mat,scalar=False,h=0):
    # Split the second coordinate first and swap coordinates.
    if scalar:
        ok=all(positive(a,b) for a,b in zip(mat[0].flat,mat[1].flat))
    else:
        n=mat.shape[-1]
        ok=True;fix=False
        for bit,item in enumerate(zip(*(a.flat for a in mat.reshape(6,n,n)))):
            if not cone(*item):
                if bit==n+1:fix=True
                else:ok=False;break
        if ok and fix:
            ok=all(cone(*(2*mat[:,:,i,2-i]+mat[:,:,1,1]).flat) for i in (0,2))
    if ok:return 1
    assert h<46
    m=mat.shape[-1]-1
    lo=down(m)
    return sum(tree(z@mat.swapaxes(-1,-2),scalar,h+1) for z in [lo,lo[::-1,::-1]])
def conv(f,g):
    v=np.zeros(tuple(m+n-1 for m,n in zip(f.shape,g.shape)),dtype=object)
    for (i,j),u in np.ndenumerate(f):
        if u:v[i:i+g.shape[0],j:j+g.shape[1]]+=u*g
    return v
def square(z):
    p,q=z
    return arr([conv(p,p)+2*conv(q,q),2*conv(p,q)])
def corner(polys):
    n=polys.shape[-1]-1
    # Change variables from tau to 1-tau directly on ordinary powers
    W=arr([[(-1)**i*comb(j,i) for j in range(n+1)] for i in range(n+1)])
    h,z,x=W@polys@W.T
    result=0
    for v in (h,square(h)-square(z)-square(x)):
        assert np.array_equal(v,v.swapaxes(1,2))
        m=v.shape[-1]-1
        V=np.zeros((2,2*m+1,m+1),dtype=object)
        for j in range(m+1):V[:,j:j+m+1,j]=v[:,:,j]
        result+=tree(power(2*m)@V@power(m).T,True)
    return result
