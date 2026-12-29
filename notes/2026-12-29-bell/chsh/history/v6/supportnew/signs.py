"""No qubit extraction cap at score 2.0726 with two fixed-sign endpoints
and only central qubits. Pure Python rational grid, leading minors."""
from fractions import Fraction as F
from math import lcm
if not __debug__: raise RuntimeError("Enable assertions.")
Q=F('0.70710678')
assert 2*Q**2<1<2*(Q+F('1e-8'))**2
k=F('.645')
h=4*k*F('2.0726')-1-F('.003')
def trig(t):
    return (1-t*t)/(1+t*t),2*t/(1+t*t)
C,S=trig(F('.3'))
def alice(i):
    a,b=trig(F(i,1000))
    c,s=trig((F(i,415)-1)/4)
    return a,b,(c+s)*Q,(c-s)*Q
def bob(j,high):
    w=F(j,415)
    c,s=trig(F(j,1000))
    if high:
        r,rr=trig(F('.23')*(1-w))
        t,tt=trig((1-w)/(1+w))
        return s,c,r*t,r,t,rr*tt
    g=2*w-w*w
    return c,s,F(1),g,g,F(0)
def leading_positive(mat):
    D=lcm(*(z.denominator for row in mat for z in row))
    A=[[int(z*D) for z in row] for row in mat]
    # Positive pivots of fraction-free Schur complementation.
    for _ in range(4):
        assert A[0][0]>0
        A=[[A[0][0]*A[i][j]-A[i][0]*A[0][j] for j in range(1,len(A))]
             for i in range(1,len(A))]
def main():
    ai=list(range(248,415,10))+[415]
    bj=list(range(0,415,10))+[415]
    assert F(248,1000)<(F('1.414')-1)*F('.6') and F('1.414')**2<2<F('1.415')**2
    assert max(y-x for t in (ai,bj) for x,y in zip(t,t[1:]))<=10
    assert F('.003')-12*F('1e-8')-4*k*2*F('1.415')*F('.01')**2>F('.002')
    n=0
    for high in (False,True):
        for j in bj:
            c,s,r,t,y,d=bob(j,high)
            assert h+C*d>0 and (h+C*d)**2>(C*r-8*k*c)**2+(S*t-8*k*s)**2
            for i in ai:
                a,b,f,g=alice(i)
                xx=f*r-8*k*a*c
                xz=g*t-8*k*a*s
                zx=g*r-8*k*b*c
                zz=-f*t+8*k*b*s
                u,v=d*f,d*g
                M=[[h+zz+v,zx,xz+u,xx-y],
                   [zx,h-zz+v,xx+y,u-xz],
                   [xz+u,xx+y,h-zz-v,-zx],
                   [xx-y,u-xz,-zx,h+zz-v]]
                leading_positive(M)
                n+=1
    print('PASS',n,'qubit blocks and',2*len(bj),'endpoint tests')
if __name__=='__main__':main()
