"""Exact qubit witnesses for the (2,3,3) theorem. See README. Python >=3.10."""
from itertools import product,combinations
from fractions import Fraction as Q
import math,sys,json
from pathlib import Path
if not __debug__:raise SystemExit("Run with assertions enabled")
def ranges(A):
    return product(*(range(d) for d in A))
def encode(W,A):
    return [1]+[int(c==v) for c,k in zip(W,A,strict=True) for v in range(1,k)]
def check_input(data):
    A=data["alice"];B=data["bob"];C=data["matrix"]
    assert B==[2,3,3] and all(type(i) is int and i>=2 for i in A+B)
    assert len(C)==1+sum(A)-len(A) and all(len(row)==1+sum(B)-len(B) and
             all(type(t) is int for t in row) for row in C)
    return A,B,C
def analyze(A,B,C):
    minimum=None; table=[];flat=sum(C,[])
    for t in ranges(B):
        y=encode(t,B)
        scores=[sum(x*w for x,w in zip(y,row)) for row in C]
        best=[];j=1; loss=scores[0]
        for a in A:
            f=[0]+scores[j:j+a-1]
            u=min(f)
            loss+=u
            best.append([i for i,v in enumerate(f) if u==v])
            j+=a-1
        if minimum is None or loss<minimum:minimum=loss;table=[]
        if loss==minimum:
            for s in product(*best):
                row=[x*q for x in encode(s,A) for q in y]
                table.append(((s,t),row))
    T=[u for u,row in table]
    r=rank([row for u,row in table])
    if r!=len(flat)-1:raise ValueError(f"Tight rank {r}, require {len(flat)-1}.")
    for i,j in product(range(len(A)),range(len(B))):
        if len({(s[i],t[j]) for s,t in T})!=A[i]*B[j]:raise ValueError("Positivity excluded")
    return minimum,T,r
def reduce_int(v):
    g=math.gcd(*v)
    return [x//g for x in v] if g>1 else v

def rank(rows):
    basis={}
    for v in rows:
        for i in range(len(v)):
            x=v[i]
            if not x:continue
            if i not in basis:
                basis[i]=v
                break
            w=basis[i]
            v=reduce_int([w[i]*t-x*y for t,y in zip(v,w)])
    return len(basis)

def positive(H):
    """Return integral x with x^T H x > 0, or None for negative semidefinite."""
    n=len(H)
    if n==0:return None
    for i in range(n):
        if H[i][i]>0:return [int(i==j) for j in range(n)]
        if H[i][i]==0:
            for j in range(n):
                if H[i][j]:
                    v=[0]*n
                    v[i]=1-H[j][j] if H[j][j]<=0 else 1
                    v[j]=1 if H[i][j]>0 else -1
                    return v
    pivot=next((i for i in range(n) if H[i][i]!=0),None)
    if pivot is None:return None
    if pivot:
        # The omitted prefix is a zero block.
        v=positive([row[pivot:] for row in H[pivot:]])
        return None if v is None else [0]*pivot+v
    a=-H[0][0]
    h=H[0][1:]
    S=[[a*t+h[i]*h[j] for j,t in enumerate(row[1:])] for i,row in enumerate(H[1:])]
    g=math.gcd(*(x for row in S for x in row))
    v=positive([[x//(g or 1) for x in row] for row in S])
    return None if v is None else reduce_int([sum(x*y for x,y in zip(h,v))]+[a*x for x in v])

def direction(A,B,C,U,V):
    n,m=len(A),len(B)
    H=[[0]*(n+m) for _ in range(n+m)]
    weights=[]
    for i,j in product(range(n),range(m)):
        def cost(x,y):
            if not (x and y):return 0
            return C[sum(A[:i])-i+x][sum(B[:j])-j+y]
        x,z=U[0][i],V[0][i]
        y,k=U[1][j],V[1][j]
        w=cost(x,y)+cost(z,k)-cost(x,k)-cost(z,y)
        if w:
            weights.append((i,n+j,w))
            H[i][i]+=w;H[n+j][n+j]+=w
            H[i][n+j]=H[n+j][i]=-w
    v=positive(H)
    if v is None:return
    q=reduce_int([2*x-min(v)-max(v) for x in v])
    M=max(map(abs,q))
    edges=[(q[i]**2,q[j]**2,w*(q[i]-q[j])**2) for i,j,w in weights]
    delta=sum(e for a,b,e in edges)
    assert delta>0 and M>0
    def score(l):
        z=l*l
        return sum(Q(e*z,2*(z+a)*(z+b)) for a,b,e in edges if e)
    l=M
    while score(l)<=0:l*=2
    return min((-score(k),[Q(x,k) for x in q]) for k in sorted({max(1,l//2),l,2*l,4*l}))

def operators(A,B,U,V,q):
    out=[]
    for a,b,x,d in zip(U[0]+U[1],V[0]+V[1],q,A+B,strict=True):
        t=1/(1+x*x)
        E=[]
        for c in range(d):
            h=int(a==c);k=int(b==c)
            E.append([k+(h-k)*t,(h-k)*x*t,h+(k-h)*t])
        out.append(E)
    return out
def evaluate(A,B,C,M):
    assert [len(E) for E in M]==A+B
    I=[Q(1),Q(0),Q(1)]
    for E in M:
        assert list(map(sum,zip(*E)))==I
        for a,b,c in E:
            assert a*a+b*b==a and c*c+b*b==c and b*(a+c)==b
    left=[I]+[R for E in M[:len(A)] for R in E[1:]]
    right=[I]+[R for E in M[len(A):] for R in E[1:]]
    return sum(Q(C[i][j],2)*(a*d+2*b*e+c*f) for i,(a,b,c) in enumerate(left)
               for j,(d,e,f) in enumerate(right))
def generate(data):
    A,B,C=check_input(data)
    local,T,r=analyze(A,B,C)
    candidates=[]
    for U,V in combinations(T,2):
        hit=direction(A,B,C,U,V)
        if hit:
            candidates.append((*hit,U,V))
            if len(candidates)>=40:break
    if not candidates:raise ArithmeticError("No direction. Check hypotheses and implementation.")
    value,q,U,V=min(candidates)
    P=operators(A,B,U,V,q)
    assert evaluate(A,B,C,P)==local+value<local
    return dict(matrix=C,alice=A,bob=B,local_min=local,tight_count=len(T),tight_rank=r,
                tight_pair=[U,V],slopes=q,projectors_00_01_11=P,
                quantum_loss=local+value,violation=-value)

def recheck(d):
    A,B,C=check_input(d)
    h,T,r=analyze(A,B,C)
    U,V=[tuple(map(tuple,x)) for x in d["tight_pair"]]
    assert U in T and V in T and h==d["local_min"] and r==d["tight_rank"] and len(T)==d["tight_count"]
    P=[[[Q(x) for x in row] for row in E] for E in d["projectors_00_01_11"]]
    assert operators(A,B,U,V,list(map(Q,d["slopes"])))==P
    loss=evaluate(A,B,C,P)
    assert loss==Q(d["quantum_loss"])==h-Q(d["violation"])<h
    print(A,B,"tight",len(T),"rank",r,"local",h,"quantum",loss,"gap",h-loss)
if __name__=="__main__":
    if len(sys.argv)>=3 and sys.argv[1]=="verify":
        for name in sys.argv[2:]:recheck(json.loads(Path(name).read_text()))
    elif len(sys.argv)==3:
        out=generate(json.loads(Path(sys.argv[1]).read_text()))
        encoded=json.dumps(out,default=str,indent=2)
        recheck(json.loads(encoded))
        Path(sys.argv[2]).write_text(encoded+"\n")
    else:raise SystemExit("Use construct.py input.json output.json or construct.py verify file.json ...")
