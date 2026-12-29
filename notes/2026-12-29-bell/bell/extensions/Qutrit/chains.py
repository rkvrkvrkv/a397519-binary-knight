"""Independently construct the three and four level chains with rational coordinates."""
from fractions import Fraction as Q
import qutrit as q
def add(X,Y):return [[a+b for a,b in zip(u,v)] for u,v in zip(X,Y)]
def mul(X,Y):return [[sum(a*b for a,b in zip(u,v)) for v in zip(*Y)]for u in X]
def scale(X,c):return [[a*c for a in u] for u in X]
def tr(X):return sum(u[i] for i,u in enumerate(X))
def diag(t):return [[Q(x) if i==j else Q(0) for i,x in enumerate(t)] for j in range(len(t))]
def build(L,path,edges):
    a=2*L-1;b=3*L-3
    d=len(path);I=diag([1]*d);zero=diag([0]*d);length=[]
    P=[];ratios={}
    for label,p,r,o in [('X',a,a,0),('Y',b,a,L-a)]:
        T=[x-o for x in path];A=(p+r)/2;e=(p-r)/2
        D=diag([e*t/(t-A) if e else 0 for t in T])
        V=[t*(2*A-t)*(1-e*e/(t-A)**2 if e else 1) for t in T]
        paired=set()
        for i,k in enumerate(edges):
            if k!=label:continue
            assert T[i]+T[i+1]==2*A and V[i]==V[i+1]>0
            D[i][i+1]=1;D[i+1][i]=V[i];ratios[i]=V[i]
            paired.update((i,i+1))
        assert not any(v for i,v in enumerate(V) if i not in paired)
        M=scale(add(diag(T),D),1/(2*p));N=scale(add(diag(T),scale(D,-1)),1/(2*r))
        if label=='X':P.extend([M,N])
        else:P.extend([add(I,scale(N,-1)),M])
    g=[Q(1)]
    for i in range(d-1):g.append(g[-1]/ratios[i])
    G=diag(g);res=scale(I,-L)

    for U,c in zip(P,[a,a,a,-b]):
        assert mul(U,U)==U
        assert mul(G,U)==mul(list(zip(*U)),G)
        res=add(res,scale(U,c))
    assert res==zero
    vals=[[tr(mul(U,V))/d for V in P] for U in P]
    print('L',L,'path',*path,'ranks',*[tr(U) for U in P])
    for row in vals:print(*row)
    if d==3:
        alpha=(L-1)/a
        for i in range(4):
            for j in range(4):
                z=Q(1,3) if i==j else ((1+2*alpha)/9 if 3 in (i,j) else alpha*alpha/3)
                assert z==vals[i][j]
                if L==q.L:assert z==q.ideal(i,j,1,1)
if __name__=='__main__':
    build(Q(3),[4,6,1,9],"XYX")
    for ell in (Q(3),Q(31,10)):build(ell,[0,3*ell-2,ell],"YX")
    for k in range(3000,3101):
        L=Q(k,1000);a=2*L-1;b=3*L-3
        def dist(x):return (0<=x<=L or 2*L-2<=x<=4*L-3)
        ends=[]
        for t,H in [(0,1),(2*a,1),(L-a,0),(L,0),(2*L-2,0),(4*L-3,0)]:
            j=0
            while dist(t):
                if t in ([0,2*a] if H==0 else [L-a,L,2*L-2,4*L-3]):
                    ends.append(j+1);break
                t=(2*a if H==0 else 3*L-2)-t
                H=1-H;j+=1;assert j<=12
        assert sorted(ends)==([3,3] if L>3 else [3,3,4,4])
    print("All checks passed")

