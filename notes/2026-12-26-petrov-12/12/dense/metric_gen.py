"""Generate metric certificates. Requires SciPy. Never used by the verifier."""
from fractions import Fraction
from itertools import combinations
from math import lcm
import numpy as np
from scipy.optimize import linprog
import sys
import time

def generate(n,p,h):
    g=(1<<h)-1
    small = h<6
    cap = {2:{2:12,3:5},3:{3:21,4:14,5:7}}
    vertices = range(n)
    subsets = lambda k:[sum(1<<v for v in group) for group in combinations(vertices,k)]
    types = sorted([(w,-s,x) for w in cap for s in cap[w] for x in subsets(s)])
    if small:types=[(w,m,x) for w,m,x in types if not x&~g or ((x&~g).bit_count()==1 and w==3 and -m<=h)]
    sets = [x for w,m,x in types]
    costs = [cap[w][-m] for w,m,x in types]
    reqs = [x for x in subsets(3) if not small or (x&g).bit_count()>=2]
    all_c = (1<<len(types))-1
    all_r = (1<<len(reqs))-1
    pc=int.bit_count
    cover = [sum(1<<j for j,R in enumerate(reqs) if pc(x&R)>=w and (not small or not (x&~g&~R))) for w,m,x in types]
    options = [sum(1<<i for i,(w,m,x) in enumerate(types) if pc(x&R)>=w and (not small or not (x&~g&~R))) for R in reqs]
    def d(s):
        return p[s.bit_length()-1] if pc(s)==1 else 0
    incompatible=[0]*len(types)
    for i,x in enumerate(sets):
        for j in range(i):
            y=sets[j]
            if costs[i]+costs[j] < max(d(x&y),d(x&~y)+d(y&~x)):
                incompatible[i]|=1<<j
                incompatible[j]|=1<<i
    edges=subsets(1)+subsets(2)
    a=np.array([[-(pc(s&t)%2) for t in edges] for s in sets]+[[int(bool(x&t)) for t in edges] for x in subsets(1)],dtype=float)
    b=np.zeros(len(edges))
    c=np.array(costs+[-x for x in p])
    fixed=list(range(len(types),len(types)+n))
    def prove(U):
        if len(U)<2:return None
        I=U+fixed
        opt=linprog(c[I],A_ub=a[I,:].T,b_ub=b,bounds=(0,1),method='highs')
        assert opt.success
        if opt.fun>=-0.00001:return None
        r=[Fraction(float(x)).limit_denominator(10000) for x in opt.x]
        mul=lcm(*(x.denominator for x in r))
        r=[int(x*mul) for x in r]
        assert min(r)>=0 and c[I]@r<0 and max(a[I,:].T@r)<=0
        return r
    count=[0,0]
    def go(U,W,F,groups):
        count[0]+=1
        opt=all_c;best=1+len(types)
        while W:
            bit=W&-W;W-=bit
            j=bit.bit_length()-1
            r=options[j]&F
            if pc(r)<best:
                opt=r;best=pc(r);t=j
        if not opt:
            print('0',t)
            return
        cert=prove(U)
        if cert:
            count[1]+=1
            print('1',*cert)
            return
        if best>len(types):raise ValueError(('unclosed',U))
        covered=0
        for i in U:covered|=cover[i]
        R=reqs[t]
        print('0',t)
        refined=[x for s in groups for x in [s&R,s&~R] if x]
        seen=set()
        while opt:
            z=opt&-opt;opt-=z
            j=z.bit_length()-1;w,m,x=types[j]
            cls=tuple(pc(x&g) for g in refined)+(w,)
            if cls in seen:continue
            seen.add(cls)
            go(U+[j],all_r&~(covered|cover[j]),F&~incompatible[j],[y for s in groups for y in [s&x,s&~x] if y])
    groups=[sum(1<<i for i in vertices if p[i]==k) for k in sorted(set(p))]
    go([],all_r,all_c,groups)
    print(n,p,count,file=sys.stderr)
if __name__=="__main__":
    h=int(sys.argv[1])
    p=[17]*h+[5]*({4:2,5:2,6:1,8:0}[h])
    generate(len(p),p,h)


