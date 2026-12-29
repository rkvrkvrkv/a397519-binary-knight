#!/usr/bin/env python3
"""Compute either marker score as exact rational 6x6 blocks.

Each 6x6 block uses rows/columns [constant, marker=1, group answers 1..4].
Add all blocks, identifying constant and marker, then add +1 to the
joint marker coefficient. No device matrices are materialized.
Run python3 lcm_weighted.py 5 7 8 9 11 13 [--weighted] [--out file.json].
"""
from fractions import Fraction as Q
import argparse, math, json

def t(n):
    return min(Q(1,2),Q(4*n,(4*n+1)*(n-1)))

def block(n,c):
    h=t(n)/4
    x,y=(h,0) if n%2==0 else (0,h)
    d=n+1+h/n-t(n)
    v=[0,-t(n),n+x,n-x,-d-y,-d+y]
    M=[[Q(a*b) for b in v] for a in v]
    b=(n+2)**2
    for i in range(1,6):
        w=130 if i==1 else 24
        M[i][i]-=2*w*b
        M[0][i]+=w*b
        M[i][0]+=w*b
        if i>1:
            M[i][0]+=24*b
            M[0][i]+=24*b
            M[i][1]-=24*b
            M[1][i]-=24*b
    return [[-c*a for a in row] for row in M]

def combine(ns,weighted):
    if min(ns)<2 or len(set(ns))!=len(ns):
        raise ValueError("Require distinct thresholds at least two")
    R=math.lcm(*ns)
    H=Q(0)
    P=1
    for n in ns:
        old=P
        P=math.lcm(P,n)
        H+=(R//old-R//P)*n**4*(n+1)/t(n)**2
    out=[]
    norm=Q(1)
    for n in ns:
        c=2*R*H/(n**4) if weighted else R*(R-1)*(n+1)/t(n)**2
        B=block(n,c)
        # Shared entries all agree in sign across blocks.
        assert B[0][0]==0 and B[0][1]==B[1][0]<0 and B[1][1]>0
        norm+=sum(abs(x) for row in B for x in row)
        out.append(dict(n=n,coefficient=c,matrix=B))
    return dict(rank=R,inputs=1+4*len(ns),constant_index=0,marker_index=1,
                marker_marker_increment=1,weighted=weighted,blocks=out,
                absolute_sum=norm,normalized_gap=1/norm)

if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("n",nargs="*",type=int,default=[5,7,8,9,11,13])
    p.add_argument("--weighted",action="store_true")
    p.add_argument("--out")
    a=p.parse_args()
    res=combine(a.n,a.weighted)
    print("Weighted",a.weighted,"rank",res["rank"],"inputs",res["inputs"],
          "normalized gap",format(float(res["normalized_gap"]),".8g"))
    if a.out:
        with open(a.out,"w") as stream:
            json.dump(res,stream,indent=2,default=str)
