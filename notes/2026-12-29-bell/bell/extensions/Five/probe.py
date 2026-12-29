"""Exact scope checks for a two-setting reduction on a Bell pair."""
from itertools import combinations,product
from fractions import Fraction as Q
import math,json,sys
from pathlib import Path
from witness import analyze,generate,recheck
if not __debug__:raise SystemExit('Run without -O')
def frozen(ind,n):
    for vals in product((0,2),repeat=n-2):
        it=iter(vals)
        yield (2,)+tuple(1 if i in ind else next(it) for i in range(1,n+1))
def best(a,b,c,d):
    # Rows (a,b), (c,d). Maximize sqrt(A+Bx)+sqrt(C+Dx).
    A=a*a+c*c;B=2*a*c;C=b*b+d*d;D=2*b*d
    end=max((abs(a+c)+abs(b+d))**2,(abs(a-c)+abs(b-d))**2)
    if B*D>=0:return Q(end)
    x=Q(D*D*A-B*B*C,B*D*(B-D))
    if abs(x)>=1:return Q(end)
    u=Q(A+B*x);v=Q(C+D*x)
    assert u>0 and v>0 and B*B*v==D*D*u
    r=u*(1-Q(D,B))**2
    assert r>=end
    return r
def examine(C,detail=False):
    h,T,r=analyze(C)
    n,m=len(C)-1,len(C[0])-1
    stats=[0,0,0,0]
    for I,J in product(combinations(range(1,n+1),2),combinations(range(1,m+1),2)):
        i,j=I;k,l=J;a,b,c,d=C[i][k],C[i][l],C[j][k],C[j][l]
        peak=best(a,b,c,d)
        base=min(sum(x*y*w for x,row in zip(s,C) for y,w in zip(t,row))-4*h
                 for s in frozen(I,n) for t in frozen(J,m))
        assert base>=0
        stats[0]+=1
        stats[1]+=int(peak==base*base)
        stats[2]+=int(peak>base*base)
        stats[3]+=int(a*b*c*d<0 and abs(a)==abs(b)==abs(c)==abs(d) and base==2*abs(a))
        if detail:print(I,J,'coefficients',a,b,c,d,'base',base,'peak^2',peak)
    return stats
if __name__=='__main__':
    data=json.loads(Path(sys.argv[1]).read_text())
    if isinstance(data,dict):
        print('Witness',*[str(x) for x in recheck(data)])
        print('Pairs, ties, violations, uniform CHSH blocks:',examine(data['matrix'],'--detail' in sys.argv))
    else:
        for i,C in enumerate(data):
            d=generate(C)
            recheck(d)
            print(i, *examine(C), d['violation'], flush=True)

