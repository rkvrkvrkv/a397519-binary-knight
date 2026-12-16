"""Exact finite checks of (19) by direct likelihood sums. Standard library only."""
from fractions import Fraction as F
from itertools import product
from math import prod
from abelian import factors

def normalize(row):
    return [F(v,sum(row)) for v in row]

def matmul(A,B):
    return [[sum(x*y for x,y in zip(row,col)) for col in zip(*B)] for row in A]

def check(group,W,P):
    # The moment identity holds at any product input, not only a maximizing one.
    b=prod(group)
    n,m=len(P),len(W[0])
    rows=[normalize(row) for row in W]
    P=normalize(P)
    X,Y=range(n),range(m)
    Q=[sum(P[x]*rows[x][y] for x in X) for y in Y]
    H=[[rows[x][y]/Q[y]-1 for y in Y] for x in X]
    # Matrix similar to the symmetric K, so no square roots are needed.
    matrix=[[P[z]*sum(Q[y]*H[x][y]*H[z][y] for y in Y) for z in X] for x in X]
    tr=[None]
    M=matrix
    for _ in range(b):
        tr.append(sum(M[x][x] for x in X))
        M=matmul(M,matrix)
    assert tr[1]==sum(P[x]*Q[y]*H[x][y]**2 for x in X for y in Y)
    assert all(0<=tr[d]<=tr[1]**d for d in range(1,b+1))
    A=list(product(*(range(k) for k in group)))
    shifts=[]
    rhs=0
    for v in A:
        shift=[A.index(tuple((x+y)%k for x,y,k in zip(u,v,group))) for u in A]
        shifts.append(shift)
        d=next(k for k in range(1,b+1) if all((k*x)%s==0 for x,s in zip(v,group)))
        rhs+=(1+tr[d])**(b//d)
    rhs=rhs/b-1
    lhs=0
    out=[(y,prod(Q[i] for i in y)) for y in product(Y,repeat=b)]
    for x in product(X,repeat=b):
        mass=prod(P[j] for j in x)
        words=[[x[i] for i in perm] for perm in shifts]
        for y,q in out:
            px=sum(prod(rows[j][k] for j,k in zip(w,y)) for w in words)/b
            lhs+=mass*(px-q)**2/q
    assert lhs==rhs
    return tr[1],rhs

def run():
    if not __debug__:raise RuntimeError('Assertions required')
    N=0
    for name,W,P in [
        ('Z',[[1,0],[1,1]],[3,2]), # capacity input for survival 1/2
        ('BEC',[[2,0,3],[0,2,3]],[1,1]),
        ('asymmetric',[[5,1,1],[1,3,2]],[3,4]),
        ('ternary-replacement',[[4,1,1],[1,4,1],[1,1,4]],[1,1,1]),
        ('ternary-erasure',[[1,0,0,3],[0,1,0,3],[0,0,1,3]],[1,1,1]),
        ('ternary-asymmetric',[[1,1,0],[0,2,1],[1,1,2]],[2,3,4])]:
        for b in range(2,5):
            for g in factors(b):
                v,moment=check(g,W,P)
                if name=='Z':assert v==F(3,8)
                if name=='BEC':assert v==F(2,5)
                if name.startswith('ternary-') and name!='ternary-asymmetric':assert v==F(1,2)
                print(name,g,'v',v,'chi^2',moment,flush=True)
                N+=1
    print('Exact general-channel moment comparisons:',N)
    print('PASS')
if __name__=='__main__':run()
