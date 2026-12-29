"""Classification of three simultaneous answer domains. Python 3.9+."""
from itertools import permutations, product, combinations_with_replacement
from collections import Counter
from fractions import Fraction
from math import gcd,lcm
from cones import dot,split,neg,add
P=list(product(range(3),repeat=3))
P3=list(permutations(range(3)))
def per(z,p):
 return sum(1<<p[j] for j in range(3) if z>>j&1)
def norm(x):
 return min(tuple(per(z,p) for z in x) for p in P3)
D=sorted(set(norm(x) for x in product(range(1,7),repeat=3)))
def var(x):
 return tuple(tuple(norm(tuple(u[i] for i in p)) for u in x) for p in P3)
def classes(d=6):
 rep={v:var((v,)) for v in D}
 for triple in combinations_with_replacement(D,3):
    if sum(t.bit_count() for x in triple for t in x)<20-d:continue
    if all(tuple(sorted(rep[v][j][0] for v in triple))>=triple for j in range(6)):yield triple
def points(tri,e):
 return [i for i,p in enumerate(P) if all(tri[j][e]>>l&1 for j,l in enumerate(p))]
def coord(p):
 return (1,)+tuple(int(x==j) for x in p for j in (1,2))
def form(p,e):
 u=coord(p);z=(0,)*7
 return [u+z,z+u,tuple(-v for v in u+u)][e]

E=[[form(p,e) for p in P] for e in range(3)]
def reduce_rows(A,n=14):
    M={};Z=(Fraction(0),)*n
    for v in A:
        w=tuple(map(Fraction,v))
        for j,r in sorted(M.items()):
            if w[j]:w=tuple(a-w[j]*b for a,b in zip(w,r))
        if not any(w):continue
        j=next(j for j,b in enumerate(w) if b)
        M[j]=tuple(a/w[j] for a in w)
    R=[]
    for j in range(n):
        if j in M:continue
        w=list(Z);w[j]=1
        for k,r in sorted(M.items(),reverse=True):
            w[k]=-dot(r,w)
        m=lcm(*(x.denominator for x in w))
        R.append(tuple(int(x*m) for x in w))
    return R
def basis(tri):
 Q=[points(tri,e) for e in range(3)]
 R=reduce_rows(E[i][v] for i,L in enumerate(Q) for v in L)
 if len(R)>5:return None
 C=[[tuple(dot(v,r) for r in R) for v in U] for U in E]
 for i in range(3):
    for j in [1,3,9]:
       if C[i][0]==C[i][j]==C[i][2*j]:return None
 return Q,C,len(R)
def atoms(Q,C):
    def cond(e,i,sign):
        if i in Q[e]:return []
        return [C[e][i] if sign>0 else neg(C[e][i])]
    return [[frozenset(cond(e,i,-1)+cond(e-1,i,1)) for i in range(27)] for e in range(3)]


def clauses(tri,Q,F,full):
    out=[]
    for e in range(3):
        for j in range(3):
            for l in range(3):
                out.append([F[e][i] for i,p in enumerate(P) if p[j]==l])
                if tri[j][e]>>l&1:
                    out.append([F[e][i]|F[(e+1)%3][i] for i in Q[e] if P[i][j]==l])
    if full:
        for i in range(27):out.append([X[i] for X in F])
    return out
def pieces(c,rays,allforms=()):
    # Each clause requires some conjunction of strict homogeneous inequalities.
    pos=set();negat=set();nextc=[]
    for cl in c:
        remain=[]
        for atoms_ in cl:
            todo=set()
            for a in atoms_:
                if a in negat:break
                if a in pos:continue
                vals=[dot(a,r) for r,h in rays]
                if max(vals)<=0:
                    negat.add(a);break
                if min(vals)>=0:pos.add(a);continue
                todo.add(a)
            else:
                if not todo:break
                remain.append(frozenset(todo))
        else:
            if not remain:return
            nextc.append(list(set(remain)))
    if not nextc:
        if not allforms:
            yield [r for r,z in rays]
            return
        a,allforms=allforms[0],allforms[1:]
    else:
        z=min(nextc,key=lambda c:(len(c),sum(map(len,c))))
        a=Counter(a for conj in z for a in conj).most_common(1)[0][0]
    A,B=split(rays,a)
    if A:yield from pieces(nextc,A,allforms)
    if B:yield from pieces(nextc,B,allforms)


def regions(tri,BC,full=False):
    Q,C,d=BC
    F=atoms(Q,C)
    cnf=clauses(tri,Q,F,full)
    plane=tuple(sorted(set(t for U in C for t in U if any(t)))) if full else ()
    for signs in product([-1,1],repeat=d):
        rr=[(tuple(s*int(i==j) for j in range(d)),(1<<d)-1-(1<<i)) for i,s in enumerate(signs)]
        yield from pieces(cnf,rr,plane)
def eligible():
    for tri in classes(5):
        BC=basis(tri)
        if BC and next(regions(tri,BC),None):
            yield tri,BC
if __name__=="__main__":
    import time
    t=time.time()
    for tri,BC in eligible():
        print(tri,BC[-1],len(list(regions(tri,BC,True))),time.time()-t,flush=True)

