"""Exercise the relaxed converse for a code invariant under one group.
All nonempty unions for all labelled degree-4 transitive groups containing
a transposition, on the six binary-input channels from orbit_audit.py.
"""
from collections import Counter
from math import fsum, lcm, log2
from orbit_audit import (CHANNELS,transitive,orbits,windows,act,words,local,
                         lik,denom,entropy,TOL)

def check(W,C,A,K):
    n,a,M=len(C[0]),len(A),len(C)
    lab,_,score,ties,size=local(W,K)
    rows=[]
    for y in words(len(W[0]),n):
        w=[lik(W,x,y) for x in C]
        peak=max(w)
        if peak:
            rows.append((y,peak,[x for x,v in zip(C,w) if v==peak]))
    L=lcm(*(len(c) for _,_,c in rows))
    X,Y,U,J,Z,JZ,UZ=(Counter() for _ in range(7))
    for y,peak,c in rows:
        Y[y]=peak*L
        z=act(y,A)
        for x in c:
            u=act(x,A)
            j=lab[u]
            v=peak*(L//len(c))
            X[x]+=v
            U[u]+=v
            J[j]+=v
            Z[z]+=v
            JZ[j,z]+=v
            UZ[u,z]+=v
    mass=sum(Y.values())
    pc=mass/(L*M*denom(W)**n)
    for (j,z),v in JZ.items():
        assert all(UZ[u,z]*len(ties[j,z])==v for u in ties[j,z])
    ell=fsum((v/mass)*log2(size[j]) for j,v in J.items())
    assert abs(entropy(U)-entropy(J)-ell)<TOL
    hzj=entropy(JZ)-entropy(J)
    assert a*entropy(Y)/n <= min(entropy(Z),a*entropy(X)/n+hzj-ell)+TOL
    d=denom(W)**a
    D=fsum((v/mass)*log2(v*d*size[j]/(J[j]*score[j,z])) for (j,z),v in JZ.items())
    I=entropy(Z)-hzj
    r=a*log2(M)/n
    assert -a*log2(pc)/n+TOL>=D+max(0,r-ell-I)
    return len(X)<M or len(set(X.values()))>1,entropy(J)+ell+TOL<r

def main():
    if not __debug__:
        raise RuntimeError('Assertions must be enabled')
    count=nonuniform=infeasible=0
    for G in transitive(4):
        win=[(A,K) for A,K,_ in windows(4,G) if len(A)==2]
        if not win:
            continue
        O=list(orbits(2,4,G))
        for mask in range(1,1<<len(O)):
            C=[x for i,Ci in enumerate(O) if mask>>i&1 for x in Ci]
            for W in CHANNELS.values():
                if len(W)==2:
                    u,v=check(W,C,*win[0])
                    count+=1
                    nonuniform+=u
                    infeasible+=v
    print('Invariant unions:',count)
    print('Nonuniform inputs given success:',nonuniform)
    print('Conditional labels failing the single-orbit entropy constraint:',infeasible)
    print('PASS')
if __name__=='__main__':
    main()
