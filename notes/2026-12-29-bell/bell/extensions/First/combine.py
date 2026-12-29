#!/usr/bin/env python3
"""Emit the binary score of the simultaneous-test theorem. Python >= 3.10.
Usage: python3 -B combine.py 5 7 8 9 11 13 --out simultaneous.json
Matrix rows and columns are 1, signal one for marker, then signal one
for each input in groups of four. Use exact arithmetic throughout.
"""
from fractions import Fraction as Q
import argparse, json, math, itertools
from first import binary,check,binary_cap

def combine(N,reweight=False):
    N=list(dict.fromkeys(N))
    assert N and min(N)>=2
    R=math.lcm(*N)
    H=Q(0)
    prefix=1
    for n in N:
        new=math.lcm(prefix,n)
        t=binary_cap(n)
        H+=(R//prefix-R//new)*(n+1)*n**4/t**2
        prefix=new
    d=2+4*len(N)
    mat=[[Q(0)]*d for _ in range(d)]
    mat[1][1]=Q(1)
    best={(a,b):Q(a*b) for a,b in itertools.product(range(2),repeat=2)}
    ideal=Q(1)
    groups=[]
    for g,n in enumerate(N):
        data=check(n,binary(n))
        t=data["scalar"];b=data["b"]
        w=[x[1] for x in data["weights"]]
        ids=[0,1]+[4*g+2+i for i in range(4)]
        D=[Q(0),-t]+w
        L=[[u*v for v in D] for u in D]
        def diff(i,c):
            L[0][i]+=c
            L[i][0]+=c
            L[i][i]-=2*c
        diff(1,130*b*b)
        for i in range(2,6):
            diff(i,24*b*b)
            L[i][0]+=24*b*b
            L[0][i]+=24*b*b
            L[i][1]-=24*b*b
            L[1][i]-=24*b*b
        W=2*R*H/n**4 if reweight else Q(R*(R-1)*(n+1),1)/t**2
        for i,j in itertools.product(range(6),repeat=2):mat[ids[i]][ids[j]]-=W*L[i][j]
        # Check all local 5-input responses. Only marker outputs are shared.
        for a,bob in best:
            terms=[]
            for bits in itertools.product((0,1),repeat=8):
                A=(1,a)+bits[:4]
                B=(1,bob)+bits[4:]
                loss=sum(L[i][j] for i in range(6) if A[i] for j in range(6) if B[j])
                alt=(sum(x*y for x,y in zip(w,A[2:]))-a*t)*(sum(x*y for x,y in zip(w,B[2:]))-bob*t)
                alt+=b*b*(24*sum(x!=y for x,y in zip(A[2:],B[2:]))+130*(a!=bob))
                alt+=24*b*b*((1-bob)*sum(A[2:])+(1-a)*sum(B[2:]))
                assert alt==loss>=0
                terms.append(loss)
            best[a,bob]-=W*min(terms)
        # Each ideal pair table lifts to a common Phi_R by reindexing.
        P=[[Q(1)]*6 for _ in range(6)]
        for i in range(2,6):
            for j in range(2,6):P[i][j]=data["joint"][i-2][j-2][1][1]
            for j in (0,1):
                P[i][j]=P[j][i]=Q(data["marginal_counts"][i-2][1],n)
        ideal-=W*sum(P[i][j]*L[i][j] for i,j in itertools.product(range(6),repeat=2))
        assert R%n==0
        groups.append(dict(n=n,indices=ids[2:],weight=W,ideal_one_one=P))

    assert ideal==1 and max(best.values())==best[0,0]==0
    assert mat[0][0]==0 and all(mat[i][j]==mat[j][i] for i,j in itertools.product(range(d),repeat=2))
    norm=sum(abs(x) for row in mat for x in row)
    uniform=sum(x*Q(1,2**((i>0)+(j>0))) for i,row in enumerate(mat) for j,x in enumerate(row))
    assert uniform<0
    print("Set",N,"R",R,"inputs",d-1,"local",max(best.values()),"quantum",ideal,
          "gap / coefficient sum",format(1/float(norm),".6g"),"uniform threshold",format(float(1/(1-uniform)),".6g"))
    if reweight and R<=5000:
        t={n:binary_cap(n) for n in N}
        resistance=sum(1/sum(t[n]**2/(n**4*(n+1)) for n in N if j%n) for j in range(1,R))
        assert resistance<=H
    return dict(reweight=reweight,order="1, marker=1, then per input signal=1 in groups of four",
                matrix=mat,R=R,groups=groups,local=0,maximum=1,
                absolute_sum=norm,uniform_output_boundary=1/(1-uniform))
if __name__=="__main__":
    if not __debug__: raise RuntimeError("Enable assertions")
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("n",nargs="*",type=int)
    p.add_argument("--out")
    p.add_argument("--weighted",action="store_true",help="use the prefix LCM version with the given insertion order")
    a=p.parse_args()
    samples=[a.n] if a.n else [[2],[2,3],[3,4,5],[5,7,8,9,11,13],[5,7,9,11,13,16,17,19]]
    for N in samples:data=combine(N,a.weighted)
    if a.out:
        with open(a.out,"w") as f:json.dump(data,f,indent=2,default=str)

