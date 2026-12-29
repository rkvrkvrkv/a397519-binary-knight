"""Exact verification of both sum-of-squares identities in ternary.json.
Only the Python 3 standard library is needed. No assertions are disabled
by running with -O. Run from any directory with ternary.json beside it.
"""
import json
from pathlib import Path

def check(ok):
    if not ok:
        raise ArithmeticError("invalid certificate")

def rank_psd(M):
    n=len(M)
    check(all(len(row)==n for row in M))
    check(all(M[i][j]==M[j][i] and type(M[i][j]) is int
              for i in range(n) for j in range(n)))
    # Exact fraction-free Schur complements. A positive diagonal pivot
    # preserves the PSD test after eliminating that row and column.
    prev=1
    for rank in range(n):
        diag=[row[k] for k,row in enumerate(M)]
        check(min(diag)>=0)
        if max(diag)==0:
            check(not any(x for row in M for x in row))
            return rank
        i=next(k for k,t in enumerate(diag) if t>0)
        pivot=M[i][i]
        ids=[j for j in range(len(M)) if j!=i]
        new=[[0]*len(ids) for _ in ids]
        for j,r in enumerate(ids):
            for k,c in enumerate(ids[:j+1]):
                q,u=divmod(pivot*M[r][c]-M[r][i]*M[i][c],prev)
                check(u==0)
                new[j][k]=new[k][j]=q
        M=new
        prev=pivot
    return n

def normal(w):
    # A letter (z,g) means the g-th power of the self-adjoint D_z.
    # Reduce using only D_z^3 = D_z and commutation between parties.
    Alice=[]
    Bob=[]
    for z,g in w:
        check(type(z) is int and z in range(4))
        check(type(g) is int and g in [1,2])
        side=Alice if z in [0,1] else Bob
        if side and side[-1][0]==z:
            g+=side.pop()[1]
        while g>2:
            g-=2
        side.append((z,g))
    return tuple(Alice+Bob)

class Poly(dict):
    def __add__(a,b):
        d=Poly(a)
        for k,v in b.items():
            d[k]=d.get(k,0)+v
            if not d[k]: del d[k]
        return d
    def __sub__(a,b):
        return a+(-1)*b
    def __rmul__(a,c):
        return Poly({w:c*x for w,x in a.items() if c*x})
    def __mul__(a,b):
        d=Poly()
        for u,x in a.items():
            for v,y in b.items():
                k=normal(u+v)
                d[k]=d.get(k,0)+x*y
                if not d[k]: del d[k]
        return d
    def adjoint(a):
        return Poly({normal(w[::-1]):v for w,v in a.items()})
    def square(a):
        return a.adjoint()*a

def energy(A):
    return sum((w*(A[i]-A[j]).square() for i,j,w in
                [(0,2,-1),(0,3,3),(1,2,3),(1,3,3)]),Poly())

def residual(A,k):
    return (2*A[0]+A[2]-3*A[3] if k==0 else 2*A[1]-A[2]-A[3])

def objective(q,sign):
    one=Poly({():1})
    D=[Poly({((i,1),):1}) for i in range(4)]
    G=[x*x for x in D]
    for A in [D,G]:
        check(2*energy(A)==residual(A,0).square()+3*residual(A,1).square())
    F=4*energy(D)-energy(G)
    J=Poly()
    B=Poly()
    for k,c in enumerate([1,3]):
        H=residual(G,k)
        B=B+c*(H.adjoint()*(2*G[0]-one)*H)
        for i in [0,1]:
            for j in [2,3]:
                J=J+c*((G[i]-G[j])*H).square()
                J=J+c*((D[i]+D[j])*H-2*residual(D,k)).square()
    return q*F-J-sign*B

def verify():
    data=json.loads(Path(__file__).with_name("ternary.json").read_text())
    q=data["q"]
    check(q==200)
    check(len(data["words"])==2 and len(data["proofs"])==2)
    for sgn,proof in zip([-1,1],data["proofs"]):
        den=proof["denominator"]
        check(type(den) is int and den>0)
        check(proof["sign"]==sgn and len(proof["gram"])==2)
        print("Checking sign",sgn)
        lhs={}
        for words,M in zip(data["words"],proof["gram"]):
            check(len(words)==len(M))
            check(all(len(w)<=3 for w in words))
            rank=rank_psd(M)
            print("Exact PSD. Matrix order",len(M),"rank",rank)
            for i,u in enumerate(words):
                for j,v in enumerate(words):
                    k=normal(u[::-1]+v)
                    lhs[k]=lhs.get(k,0)+M[i][j]
        rhs=den*objective(q,sgn)
        check({w:c for w,c in lhs.items() if c}==rhs)
        print("All",len(lhs),"reduced coefficients checked,",len(rhs),"nonzero.")
    print("Both identities proved. The constant q equals",q)

if __name__=="__main__":
    verify()
