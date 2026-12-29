"""Tilted-channel coefficient matrix checks for version 4.
Adapted from upper_direct.py of the technical audit. Read fine.json from argv.
Exact integer arrays and rational interpolation, requiring NumPy.
"""
from fractions import Fraction as F
import numpy as np
from pathlib import Path
from math import comb
from functools import lru_cache
import json,sys
if not __debug__: raise RuntimeError('Assertions required')
root=Path(__file__).parent
ds=json.loads(Path(sys.argv[1]).read_text())
rows=ds['rows']
W=ds['W']; r_count=len(W)
rot=ds['rot']
P=ds['P']; knots=len(P)-1
k=F(ds['k'])
assert len(rows)==2*r_count and 0<=rot<=r_count and all(len(r)==2*knots-1 and all(type(t)==int for t in r) for r in rows)
assert all(type(x)==int for x in W+P) and P[0]==0 and P[-1]==1000 and k>0 and all(y>x for x,y in zip(P,P[1:]))
assert min(W)>0 and sum(W)==10**9
nodes=[F(z,10000) for z in [0,203,794,1726,2923,4288,5712,7077,8274,9206,9797,10000]]
def a(u):return np.array(u,dtype=object)
def poly(*u):return a(u)
def add(*args):
    ans=a([0]*max(map(len,args)))
    for p in args:ans[:len(p)]+=p
    return ans
def mul(*args):
    ans=poly(1)
    for p in args:ans=np.convolve(ans,p)
    return ans
def val(u,x):
    r=0
    for z in u[::-1]:r=r*x+z
    return r
def natural(data):
    # Slopes at knots via the Hermite continuity equations.
    y=[F(j,10**9) for j in data]
    h=np.diff(a(P));d=np.diff(a(y))/h
    rows=[[0,2,1,3*d[0]]]+[[h[i],2*(h[i]+h[i-1]),h[i-1],3*(h[i]*d[i-1]+h[i-1]*d[i])] for i in range(1,knots)]+[[1,2,0,3*d[-1]]]
    for j in range(1,knots+1):
        ratio=F(rows[j][0],rows[j-1][1])
        for i in [1,3]:rows[j][i]-=ratio*rows[j-1][i+1 if i==1 else 3]
    b=[F(0)]*(knots+2)
    for j in reversed(range(knots+1)):b[j]=(rows[j][-1]-rows[j][2]*b[j+1])/rows[j][1]
    result=[]
    for i,step in enumerate(h):
        c2=y[i+1]-b[i+1]*step/3
        if i==knots-1:c2*=F(ds['scale'],2000000)
        cp=[F(round(t*10**10),10**10) for t in (y[i],y[i]+b[i]*step/3,c2,y[i+1])]
        v=[cp[0],3*(cp[1]-cp[0]),3*(cp[2]-2*cp[1]+cp[0]),cp[3]-3*cp[2]+3*cp[1]-cp[0]]
        result.append(v)
    return result
def interpolate(values):
    u=a(values)
    coeff=[]
    for i in range(12):
        coeff.append(u[0])
        if i<11:u=np.diff(u)/(a(nodes[i+1:])-a(nodes[:11-i]))
    p=poly(coeff[-1])
    for i in reversed(range(11)):p=add(mul(p,poly(-nodes[i],1)),poly(coeff[i]))
    assert all(val(p,z)==v for z,v in zip(nodes,values))
    out=a([int(round(t*10**16)) for t in p])
    out[-1]+=int(round(values[-1]*10**16))-sum(out)
    return out
D=2*10**22
delta=F(ds['delta'],10**9)
def family(index):
    row=rows[index]
    if index%r_count<rot:
        B0=ds['tilts'][index%r_count+rot*(index//r_count)]
        assert len(B0)==knots-1 and all(type(v)==int for v in B0)
        arcs=natural([0]+B0+[0])
    for i,(U,V) in enumerate(zip(natural(row[:knots]+[0]),natural([10**9]+row[knots:]+[0]))):
        if index%r_count<rot:AR=arcs[i]
        w=poly(1000-P[i],P[i]-P[i+1])
        def sample(z):
            t=val(w,z)/1000
            u,v=val(U,z),val(V,z)
            if t==0:
                assert u==v==0
                f,g=(sum(j*q[j] for j in range(1,4))*1000/w[1] for q in (U,V))
            else:f,g=u/t,v/t
            A,B=1+u*u,1+v*v
            if index%r_count>=rot:
                return 2*f*f/A+delta,2*g*g/B+delta,2*(f*f+g*g)/(A*B)+delta,4*f*g/(A*B)
            # columns (m,n,0), (-nc,mc,s), (ns,-ms,c), with local orientation
            tilt=val(AR,z)
            h=tilt/t if t!=0 else sum(j*AR[j] for j in range(1,4))*1000/w[1]
            m=(1-tilt*tilt)/(1+tilt*tilt)
            n=2*h/(1+tilt*tilt) # sine of output tilt divided by t
            N=2*h*h/(1+tilt*tilt) # (1-m)/t²
            P0=1-delta*t*t
            ans=[delta+P0*N,P0*n]
            for e in [1,-1]:
                C=2*(g+e*f)**2/(A*B)
                c=1-t*t*C
                S=e*2*(g+e*f)*(1-e*u*v)/(A*B)
                ans.extend([delta+P0*C, P0*S, delta+P0*(N+m*C), P0*m*S, P0*n*c, P0*n*S*t])
            return ans
        controls=[interpolate(t) for t in zip(*(sample(z) for z in nodes))]
        w2=mul(w,w)*2
        def coeff(t):return add(poly(D),-mul(w2,t))
        def off(t):return 2000*mul(w,t)
        if index%r_count>=rot:
            f,g,l,r=controls
            yield coeff(f),coeff(g),coeff(l),mul(w2,r)
        else:
            assert len(controls)==14
            yield tuple(coeff(v) if a in (0,2,4,8,10) else off(v) for a,v in enumerate(controls))
@lru_cache(None)
def convert(n):
    return a([[comb(n-i,j-i) if i<=j else 0 for i in range(n+1)] for j in range(n+1)])
@lru_cache(None)
def half(n):
    return [a([[2**(n-j)*comb(n-i,j-i) if i<=j else 0 for i in range(n+1)] for j in range(n+1)]),
            a([[2**j*comb(i,j) if j<=i else 0 for i in range(n+1)] for j in range(n+1)])]
def bern(p,n):
    assert len(p)<=n+1
    return convert(n)[:,:len(p)]@p
def cp_test(p):
    def rec(b,d):
        if min(b)>=0:return 1
        assert d<14
        return sum(rec(m@b,d+1) for m in half(len(b)-1))
    return rec(bern(p,len(p)-1),0)
def cp4(data):
    # Cartesian row and column order (main,secondary,Y). A convex
    # mixture of SO(3) rotations follows from a PSD quaternion moment.
    from itertools import combinations
    m,n,c,s,mc,ms,nc,ns=data
    d=poly(D)
    Q=[[add(d,m,mc,c),add(s,ms),ns,add(n,nc)],
       [add(s,ms),add(d,m,-mc,-c),add(n,-nc),ns],
       [ns,add(n,-nc),add(d,-m,mc,-c),add(s,-ms)],
       [add(n,nc),ns,add(s,-ms),add(d,-m,-mc,c)]]
    def det(A):
        if len(A)==1:return A[0][0]
        return add(*(mul(((-1)**i)*t,det([row[:i]+row[i+1:] for row in A[1:]])) for i,t in enumerate(A[0])))
    # Characteristic coefficients suffice for a real symmetric matrix.
    for k in (2,3,4):
        yield add(*(det([[Q[i][j] for j in inds] for i in inds]) for inds in combinations(range(4),k)))
def channels():
    out=[list(family(i)) for i in range(2*r_count)]
    n=parts=0
    for j,L in enumerate(out):
        for i,v in enumerate(L):
            if j%r_count>=rot:
                r,z,y,t=v
                for e in (1,-1):
                    f=add(poly(D),e*y);g=add(r,e*z)
                    parts+=cp_test(f)+cp_test(add(mul(f,f),-mul(g,g),-mul(t,t)))
                    n+=2
            else:
                for h in (2,8):
                    for k,f in enumerate(cp4(v[:2]+v[h:h+6])):
                        try: parts+=cp_test(f)
                        except AssertionError:print('CP failure',j,i,h,k,flush=True);raise
                        n+=1
    print('CP polynomials',n,'pieces',parts,flush=True)
    return out
# Represent an element of Z[sqrt(2)] by a pair. Basis entries in one variable
# include binomial factors. Products across axes are outer products.
def outer(x,y):
    return a([np.outer(x[0],y[0])+2*np.outer(x[1],y[1]),np.outer(x[0],y[1])+np.outer(x[1],y[0])])
def rt(x):return a([2*x[1],x[0]])
def frame(i,Fams):
    p=poly(P[i],P[i+1]-P[i])
    poly2=mul(p,p)
    num=poly(10**6)
    def coord(A,B):return a([bern(A,15),bern(B,15)])
    den=add(num,3*poly2),-2*poly2
    co=coord(add(num,-3*poly2),2*poly2)
    si=coord(-2000*p,2000*p)
    T=[]
    for j in range(2*r_count):
        def lift(f):return coord(mul(den[0],f),mul(den[1],f))
        L=[lift(f) for f in Fams[j][i]]
        T.append(L)
    return (coord(*den),co,si,T)
def split(v):
    m,n,c,s,mc,ms,nc,ns,d,t,nd,nt,md,mt=v
    def half(u):
        assert all(e%2==0 for e in u.flat)
        return u//2
    # Pauli components of T in (I,Z,X,XZ), Y-plane and T-plane signs.
    return m,n,half(nd+mc),half(nd-mc),-half(md+nc),half(nc-md),half(c+d),s,t,ns-nt,mt-ms
def blocks(fr1,fr2,K):
    n,c,d,A=fr1;N,C,S,B=fr2
    den=outer(n,N)
    M=2*sum(W)*D*D
    num,div=K.numerator,K.denominator
    SS=[split(v) if j%r_count<rot else v for j,v in enumerate(A)]
    TT=[split(v) if j%r_count<rot else v for j,v in enumerate(B)]
    for e in (1,-1):
        H=8*M*(8*num*rt(den)-3*div*den)
        Z=-64*num*M*(outer(c,C)+e*outer(d,S))
        X=-64*num*M*(outer(d,C)+e*outer(c,S))
        for j in range(2*r_count):
            w=W[j%r_count]*div
            u,v=SS[j],TT[(j+r_count)%(2*r_count)]
            if j%r_count>=rot:
                r,t,y,f=u;R,T,Y,V=v
                Z+=4*w*rt(outer(r,R)+e*outer(t,T))
                X+=4*w*rt(outer(t,R)+e*outer(r,T))
                H+=8*w*(e*outer(y,Y)+outer(f,V))
            else:
                m,k,p,h,q,g,y,s,t,a0,a1=u
                M0,K0,P0,H0,Q0,G0,Y0,S0,T0,B0,B1=v
                H+=e*w*(8*outer(y,Y0)+rt(outer(a0,B0+B1)+outer(a1,B0-B1)))
                Z+=4*w*rt(outer(m,M0)+e*(outer(p,P0)+outer(h,Q0)+outer(q,H0)-outer(g,G0)))
                Z+=2*e*w*(outer(t,T0+S0)+outer(s,T0-S0))
                X+=4*w*rt(outer(p,M0)+outer(h,K0)+e*(outer(m,P0)+outer(k,H0)))
        yield e,a([H,Z,X])
def pos(x,y):
    if x>=0:return y>=0 or x*x>=2*y*y
    return y>=0 and 2*y*y>=x*x
def cone(h,f,z,k,x,d):
    return pos(h,f) and pos(h*h+2*f*f-z*z-2*k*k-x*x-2*d*d,2*(h*f-z*k-x*d))
def prove(B,depth=0):
    # B in axes H,Z,X x basis 1,Q x 16 x 16
    first=None
    for k,z in enumerate(zip(*(row.flat for row in B.reshape(6,16,16)))):
        if not cone(*z):
            if k!=14*16+14 or first is not None:first=-1;break
            first=k
    if first is None:return (1,depth,0)
    if first>0 and all(cone(*(2*B[:,:,i,j]+B[:,:,14,14]).flat) for i,j in [(13,15),(15,13)]):
        return (1,depth,1)
    assert depth<31,('failed',depth)
    # Bisect longer axis, preserving the positive binomial scale.
    if depth%2:sons=[B@v.T for v in half(15)]
    else:sons=[v@B for v in half(15)]
    x,y=[prove(sub,depth+1) for sub in sons]
    return (x[0]+y[0],max(x[1],y[1]),x[2]+y[2])
def main(k):
    channels0=channels()
    grid=[frame(i,channels0) for i in range(knots)]
    cnt=0;deep=0;corner=0
    for i in range(knots):
        for j in range(i,knots):
            for e,B in blocks(grid[i],grid[j],k):
                try:n,d,c=prove(B)
                except AssertionError:print('FAILED',i,j,e);raise
                cnt+=n;deep=max(d,deep);corner+=c
        print('i',i,'cumulative leaves',cnt,'depth',deep,'special',corner,flush=True)
    print('PASS',knots*(knots+1),'blocks, slope',k)
    from math import isqrt
    upper=2*F(isqrt(2*10**60)+1,10**30)-1/(2*k)
    print('strict upper ceil x1e14',-(-upper*10**14//1))
if __name__=='__main__':main(k)
