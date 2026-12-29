"""Independent exact reconstruction by multiplying the affine response arrays.
All Bloch data are kept rational until the final target contraction. Order X,Z,Y.
"""
from fractions import Fraction as F
from math import lcm
from functools import lru_cache
if not __debug__:raise RuntimeError('Assertions required')
z=[F(x,10**7) for x in [6602008, 914622, 1297298, -1365580, -247359, 9875311, -10275161, 2028269, 998219, 917821, 1237260, 2373060, -754526, 9988904, -11800939, 5885345, -588472, 458097, 763759, 4393498, -2442464, 16800346, 6541622, 6629225, -3010465, 4232899, 3638522, 10131130, -3623487, 2275398, 2531517, 5802706, 4644481, -1927137, -1937334, 9997646, -5393878, 377699, -986994]]
k=z[0]; weight=z[21]**2/(1+z[21]**2)
R=F('0.70710678118654')
assert 2*R*R<1<2*(R+F('1e-14'))**2
def cs(t):return (1-t*t)/(1+t*t),2*t/(1+t*t)
def data(x,j):
    l=1+4*j if j<5 else 23+4*(j-5)
    a,b,c,d=z[l:l+4]
    f=a+b*x+c*x*x+d*(max(0,x-1) if j in (0,1,5,6) else x**3)
    return cs((1-x)*f)
@lru_cache(None)
def alice(i,high):
    if i==-1:
        w,v=cs(z[22])
        return (0,1), [(0,1,0)], [(0,w,v)]
    a=cs(F(i,1000));x=F(100000*i,41421356)
    if high:x=2-x;a=a[::-1]
    P,p=data(x,0);H,h=data(x,1)
    A=[(0,p*h,0),(P,0,0),(0,P*H,0),(0,0,H)]
    P,p=data(x,5);H,h=data(x,6)
    return a,A,[(0,0,p*h),(P,0,0),(0,H,0),(0,0,P*H)]
@lru_cache(None)
def bob(j):
    y=F(100000*j,41421356)
    B,b=data(y,2);H,u=data(y,3);g,t=data(y,4)
    d=b*u
    # Raw output frame, before multiplication by the Bell correlation.
    M=[(t*d,-g*d,0),(g*B,t*B,0),(-t*B*H,g*B*H,0),(0,0,H)]
    B,b=data(y,7);H,u=data(y,8)
    return cs(F(j,1000)),M,[(0,0,b*u),(B,0,0),(0,H,0),(0,0,B*H)]
def dot(u,v):
    x,y,z=u;r,s,t=v
    return R*(x*(r+s)+y*(r-s))+z*t
def prove(m):
    D=lcm(*(x.denominator for r in m for x in r))
    A=[[int(x*D) for x in r] for r in m]
    for _ in range(len(m)):
        assert A[0][0]>0
        A=[[A[i][j]*A[0][0]-A[i][0]*A[0][j] for j in range(1,len(A))]
           for i in range(1,len(A))]

def check(i,hi,j):
    (c,s),a,A=alice(i,hi)
    (C,S),b,B=bob(j)
    def val(m,n):
        return weight*dot(a[m],b[n])+(1-weight)*dot(A[m],B[n])
    h=val(0,0)+4*k*F('2.0726')-1-F('.00296')
    if i==-1:
        x=val(0,1)-8*k*C
        y=val(0,2)+8*k*S
        prove([[h+y,x],[x,h-y]])
        return
    u,v,w,t=val(1,0),val(2,0),val(0,1),val(0,2)
    xx=val(1,1)-8*k*c*C
    xz=val(1,2)-8*k*c*S
    zx=val(2,1)-8*k*s*C
    zz=val(2,2)+8*k*s*S
    yy=val(3,3)
    prove([[h+v+t+zz,w+zx,u+xz,xx-yy],
           [w+zx,h+v-t-zz,xx+yy,u-xz],
           [u+xz,xx+yy,h-v+t-zz,w-zx],
           [xx-yy,u-xz,w-zx,h-v-t+zz]])
def main():
    g=list(range(0,415,4))+[415]
    p=list(range(248,415,4))+[415]
    assert F('1.414')**2<2<F('1.415')**2 and F('.248')<F('.414')*F('.6')
    assert all(0<b-a<=4 for grid in (g,p) for a,b in zip(grid,grid[1:]))
    assert F('.00296')-32*F('1e-14')-4*k*2*F('1.415')*F('.004')**2>F('.0028')
    assert F('.0028')>4*k*F('.00106')
    assert F('.786')>k and F('.015')/4-F('.786')*F('.001061')>F('.0007')
    eta=F('3.4e-8')
    assert ((1-eta)*F('.5007')-F('.5'))**2>32*(1-eta)**2*k*k*eta
    assert F('.0028')+4*k*(F('2.07261202678387644')-F('2.0726'))>F('.000707')*F('4.0028')
    assert (2+4*k*(2*F('1.414214')-F('2.0726')))<4 and F('1.414214')**2>2
    for j in g:
        check(-1,True,j)
        for high,grid in ((False,g),(True,p)):
            for i in grid:
                try:check(i,high,j)
                except AssertionError:print('failed',i,high,j);raise
    print('PASS signed obstruction',len(g)*(len(g)+len(p)),'full matrices and',len(g),'flag tests')
if __name__=='__main__':main()
