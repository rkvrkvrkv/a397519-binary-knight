"""Missing zero outcome: an independent exact check in projection coordinates.
Use Python 3.10+ and put four.json beside this program. No external modules.
The nonzero outcomes are encoded by a=0,1,2,3 in this program. The
distinguished Bell output 0 is represented instead by the complementary
projection. The two encodings are deliberately kept separate.
"""
from pathlib import Path
from itertools import permutations
from collections import defaultdict
from functools import lru_cache
import json

def check(ok):
    if not ok: raise ArithmeticError('invalid certificate')

def prove_psd(A):
    check(len(A)>0 and all(len(row)==len(A) for row in A))
    check(all(type(x)==int and x==A[j][i] for i,row in enumerate(A)
              for j,x in enumerate(row)))
    # Exact successive principal Schur complements, scaled by a positive
    # determinant to avoid fractions. A zero diagonal needs a zero row.
    prev=1
    r=0
    while A:
        d=A[0][0]
        if d==0:
            check(not any(A[0]))
            A=[row[1:] for row in A[1:]]
            continue
        check(d>0)
        B=[]
        for row in A[1:]:
            b=[]
            for x,y in zip(row[1:],A[0][1:]):
                q,left=divmod(x*d-row[0]*y,prev)
                check(left==0)
                b.append(q)
            B.append(b)
        prev=d
        A=B
        r+=1
    return r

@lru_cache(None)
def reduce_word(word):
    # This reduction uses orthogonality at each input, plus commutation
    # between parties. It does not use any Fourier multiplication rule.
    out=[]
    for side in [0,1]:
        for z,a in word:
            if z//2!=side:continue
            if out and out[-1][0]==z:
                if out[-1][1]!=a:return None
            else:
                out.append((z,a))
    return tuple(out)

def mul(A,B):
    C=defaultdict(int)
    for u,x in A.items():
        for v,y in B.items():
            w=reduce_word(u+v)
            if w is not None:C[w]+=x*y
    return {w:x for w,x in C.items() if x}

def increment(A,c,B):
    for w,x in B.items(): A[w]+=c*x

def verify(data):
    a0=data['anchor']
    m=data['denominator']
    check(type(m)==int and m>0)
    # P[z][4] means the distinguished output, which is absent at a0.
    I={():1}
    P=[]
    for z in range(4):
        t=[{((z,a),):1} for a in range(4)]
        rest=defaultdict(int,I)
        for a in range(3 if z==a0 else 4):increment(rest,-1,t[a])
        if z==a0: t[3]=dict(rest)
        t.append({} if z==a0 else dict(rest))
        P.append(t)
    L=defaultdict(int)
    for i,j,w in [(0,2,-1),(0,3,3),(1,2,3),(1,3,3)]:
        for a in range(5):
            for b in range(5):
                d=0 if a==b else 1 if 4 in (a,b) else 4
                increment(L,w*d,mul(P[i][a],P[j][b]))
    # A character is extended by zero on the distinguished output.
    def expand(word,p):
        out=I
        for z,g in word:
            check(z in range(4) and g in range(4))
            f=defaultdict(int)
            for a in range(4):
                increment(f,(-1)**((p[g]&a).bit_count()),P[z][a])
            out=mul(out,f)
        return out
    result=defaultdict(int)
    check(len(data['words'])==len(data['gram'])==2)
    for words,M in zip(data['words'],data['gram']):
        check(len(words)==len(M) and max(map(len,words))<=2)
        rank=prove_psd(M)
        print('anchor',a0,'order',len(M),'rank',rank)
        for perm in permutations((1,2,3)):
            V=[expand(w,(0,)+perm) for w in words]
            for i,row in enumerate(M):
                col=defaultdict(int)
                for c,v in zip(row,V):
                    increment(col,c,v)
                adj={w[::-1]:c for w,c in V[i].items()}
                increment(result,1,mul(adj,col))
    # Sum over the six permutations, each with target twice the loss.
    print('nonzero coefficients',sum(v!=0 for v in result.values()))
    increment(result,-12*m,L)
    check(not any(result.values()))

if __name__=='__main__':
    data=json.loads(Path(__file__).with_name('four.json').read_text())
    check([d['anchor'] for d in data]==[0,1])
    for d in data:verify(d)
    for r in range(4,10):
        sizes=[(r+j)//4 for j in range(4)]
        check(sum(sizes)==r)
        check(3*(r-2)*(r*(r-1)-sum(s*(s-1) for s in sizes))>=2*r*(r-1)**2)
    print('Both projection identities verified. Balanced partitions checked.')

