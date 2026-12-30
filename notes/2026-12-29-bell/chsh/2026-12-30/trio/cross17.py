"""Independent exact tests for XVII, starting from the physical operator."""
from itertools import permutations
from fractions import Fraction as Q
import random as rng
from math import isqrt
assert __debug__
Ks=((815,815,0),(720,930,-235),(820,975,-123))
def kron(A,B):
 return [[z*w for z in a for w in b] for a in A for b in B]
def mult(A,B):
 return [[sum(x*y for x,y in zip(r,c)) for c in zip(*B)] for r in A]
def trans(A):return list(zip(*A))
def add(*args):
 return [[sum(h*a[i][j] for h,a in args) for j in range(len(args[0][1]))] for i in range(len(args[0][1]))]
I=[[1,0],[0,1]]
Z=[[1,0],[0,-1]]
X=[[0,1],[1,0]]
J=kron(I,I)
T2=[[i in (0,3) and j in (0,3) for j in range(4)] for i in range(4)]
def R(K):
 x,y,w=K
 H=kron([[x,w],[0,y]],I)
 return mult(trans(H),mult(add((1,T2),(-1,J)),H))
def CH(c,t,v):
 return add((c,kron(Z,Z)),(t,kron(X,X)),(v,kron(Z,X)))
def mat(p,a,k):
 c=1-p*p
 return add(((1+p*p)*(1+a*a),add((1,R(k)),(10**6*24142//10000,J))),(-2414200,CH(c*(1+a*a),4*p*a,2*p*(1-a*a))))
def bd(A):
 return [A[0],add((2,A[1]),(Q(-1,2),A[0]),(Q(-1,2),A[2])),A[2]]
def control(r,j,n,k):
 h=Q(1,2*n)
 return sum([bd(vals) for vals in zip(*(bd([mat((2*r+i)*h,(2*j+l)*h,k) for i in range(3)]) for l in range(3)))],[])
perms={n:[(p,(-1)**sum(p[i]>p[j] for i in range(n) for j in range(i+1,n))) for p in permutations(range(n))] for n in range(1,5)}
def pd(A):
 # Test determinants by the definition, integer after clearing denominators.
 A=[[int(x*2**40) for x in row] for row in A]
 for n in range(1,5):
    m=0
    for p,s in perms[n]:
        for i,k in enumerate(p):s*=A[i][k]
        m+=s
    if m<=0:return False
 return True
# Check the upper endpoint too, directly from the operator.
def both(A,K):
 # M=24142*100*(E-W)+L R(K). Recover L from the trace relative to R.
 R0=R(K)
 L=sum(A[i][i] for i in range(4))/(4*2414200+sum(R0[i][i] for i in range(4)))
 B=add((24143,A),(-L,R0))
 for M in (A,B):
    for row in M:
        for x in row:assert (2**40)%Q(x).denominator==0
    if not pd(M):return False
 return True
def cs(q):return (1-q*q)/(1+q*q),2*q/(1+q*q)
count=[0,0,0,0,0]
def boxes(i,j,n):
 a,b=cs(Q(i,n));c,d=cs(Q(i+1,n))
 t=cs(Q(j,n))[1];u=cs(Q(j+1,n))[1]
 if 2*a*d*u<=Q(1,2):count[3]+=1;return
 if 2*b*c*t>=Q(33,50):count[4]+=1;return
 for l,k in enumerate(Ks):
    if all(both(A,k) for A in control(i,j,n,k)):
        count[l]+=1;return
 assert n<256
 for x in [0,1]:
    for y in [0,1]:boxes(2*i+x,2*j+y,n*2)
def det(A):
 total=0
 for p,s in perms[len(A)]:
    for i,k in enumerate(p):s*=A[i][k]
    total+=s
 return total
rng.seed(1719)
for i in range(600):
 p=Q(rng.randrange(1,999),1000);a=Q(rng.randrange(1,999),1000)
 c,b=cs(p);z,m=cs(a);t=b*m;v=b*z
 d=c*(1+2*c);r=Q(24143,10000)
 ysq=r*c*c/d;xys=r*c*t;xsq=r*d*t*t;w=-v/(1+c)
 U=[[0,0,0,0],[0,xsq,-xys,w*xys],[0,-xys,ysq,-w*ysq],[0,w*xys,-w*ysq,w*w*ysq]]
 P=[[U[2*(i//2)+j%2][2*(j//2)+i%2] for j in range(4)] for i in range(4)]
 M=add((r,J),(-r,CH(c,t,v)),(-1,P))
 E=add((1,M),(1,U))
 assert E[0][3]==-r*t*(1-c) and E[1][2]==-r*t*(1+c)
 assert all(det([row[:l] for row in M[:l]])>=0 for l in range(1,5))
 if 4*c*t<=1:
    assert (1-xsq)*(1-ysq)>w*w*ysq and ysq<1
print('600 exact partial-transpose identities and determinant checks passed.',flush=True)
boxes(0,0,1)
print('Independent Choi matrices and midpoint interpolation',count)
assert count==[216,78,82,351,66]
