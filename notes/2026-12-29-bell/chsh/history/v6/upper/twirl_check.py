"""Verify the projected-angle formula and the rotated-channel specialization.
Exact integer arithmetic. Physical row/column order throughout is X, Z, Y.
"""
from itertools import product
if not __debug__: raise RuntimeError("Enable assertions")
I=((1,0,0),(0,1,0),(0,0,1))
H=((0,1,0),(1,0,0),(0,0,-1))
X=((1,0,0),(0,-1,0),(0,0,-1))
Y=((-1,0,0),(0,-1,0),(0,0,1))
C=((1,0,0),(0,1,0),(0,0,-1))
O=(((0,0,0),(0,0,0),(0,0,2)),((1,1,0),(1,-1,0),(0,0,0)))
def tr(M):return tuple(zip(*M))
def prod(A,B):return tuple(tuple(sum(u*v for u,v in zip(row,col)) for col in tr(B)) for row in A)
def add(A,B):return tuple(tuple(x+y for x,y in zip(a,b)) for a,b in zip(A,B))
def mul(A,u):return tuple(tuple(x*u for x in a) for a in A)
def conj(A,M,B):return prod(prod(tr(A),M),B)
def basis(i):return [int(i==j) for j in range(14)]
def channel(v,j):
    m,n,c,s,mc,ms,nc,ns,d,t,nd,nt,md,mt=v
    if not j:return ((m,-nc,ns),(n,mc,-ms),(0,s,c))
    return ((nd,n,-nt),(-md,m,mt),(t,0,d))
def coeff(v):
    m,n,c,s,mc,ms,nc,ns,d,t,nd,nt,md,mt=v
    return 2*m,2*n,nd+mc,nd-mc,-md-nc,nc-md,c+d,s,t,ns-nt,mt-ms
def target(v,w):
    m,k,p,h,q,g,y,s,t,a0,a1=coeff(v)
    M,K,P,H,Q,G,Y,S,T,B0,B1=coeff(w)
    # Pair of integer matrices representing 8 times the target coefficients.
    return (((0,0,0),(0,-2*(t*(T+S)+s*(T-S)),0),(0,0,2*y*Y)),
            ((m*M,m*P+k*H,0),(p*M+h*K,-p*P-h*Q-q*H+g*G,0),(0,0,a0*(B0+B1)+a1*(B0-B1))))
def twirl(testall=False):
    G=[]
    for r,d,e,f in product((0,1),repeat=4):
        U=prod((I,H)[r],(I,X)[d]);V=prod((I,X)[r],(I,H)[d])
        W=prod((I,Y)[e],(I,C)[f])
        G.append((r,d,prod(U,W),prod(V,W)))
    for _,_,U,V in G:
        for t in O:assert conj(U,t,V)==t
    single=G[:4]
    assert len({(a,b) for _,_,a,b in G})==16
    for j,k,A,B in G:
        assert {(r^j,d^k,prod(U,A),prod(V,B)) for r,d,U,V in G}==set(G)
    print("Group and target invariance passed")
    for j,k in product((0,1),repeat=2):
        A=prod((I,H)[j],(I,X)[k]); B=prod((I,X)[j],(I,H)[k])
        for a,b in product(range(14),repeat=2):
            u,v=basis(a),basis(b)
            for i,t in enumerate(O):
                w=mul(I,0)
                for r,d,U,V in G:
                    w=add(w,conj(prod(channel(u,j^r),U),t,prod(channel(v,k^d),V)))
                assert conj(A,w,B)==mul(target(u,v)[i],4),(j,k,a,b,i)
    print('All four reflected label pairs verified on 2 x 14 x 14 bilinear basis elements')
def quaternions():
    # Quaternion map on a formal basis for the 8 coefficients
    for i in range(-1,8):
        m,n,c,s,u,v,w,t=[int(j==i) for j in range(8)]
        r=int(i==-1)
        M=((r+m+u+c,s+v,t,n+w),(s+v,r+m-u-c,n-w,t),
           (t,n-w,r-m+u-c,s-v),(n+w,t,s-v,r-m-u+c))
        (a,b,g,d),(_,e,f,h),(_,_,j,k),(_,_,_,l)=M
        Q=((a+e-j-l,2*(f-d),2*(h+g)),(2*(f+d),a-e+j-l,2*(k-b)),
            (2*(h-g),2*(k+b),a-e-j+l))
        assert Q==mul(((m,-w,t),(n,u,-v),(0,s,c)),4)
        assert a+e+j+l==4*r
    print('Linear quaternion formulas pass')
if __name__=='__main__':quaternions();twirl()

