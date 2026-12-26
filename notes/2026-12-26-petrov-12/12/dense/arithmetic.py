"""Independent arithmetic checks for Proof.md and the profiles of §8.
Run: python3 -B arithmetic.py ../../petrov26/12 paired_alt.log
"""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement as combos
from pathlib import Path
import sys

def require(condition):
    if not condition:
        raise ArithmeticError("failed arithmetic check")

def cut_bounds(h, t, cap):
    # a <= cap+(h-5)t - hj and b <= cap-5t+(12-h)j.
    j_lo = -((cap-5*t)//(12-h))
    j_hi = (cap+(h-5)*t)//h
    return {j: (cap+(h-5)*t-h*j,cap-5*t+(12-h)*j)
            for j in range(j_lo,j_hi+1)}

def values():
    for h in (5,7):
        f = [h*(h*t//12)+min(h,(h*t)%12)-(h-5)*t for t in range(13)]
        require(f == [0,5,5,8,10,11,15,15,19,20,22,25,25])
        print('h =', h)
        for w in (2,3):
            sizes = [t for t in range(w,13) if f[t] < 5*w]
            require(sizes == list(range(w,2*w)))
            costs = {}
            for t in sizes:
                bounds = cut_bounds(h,t,5*w-1)
                costs[t] = max(map(sum,bounds.values()))
                print('w,t =', w,t,'j:(a,b) =', bounds, 'm <=',costs[t])
            for u in sizes:
                x = max(v+7*(t-u) for t,v in costs.items() if t>=u)
                require(x == (12 if w==2 else 21)-7*(u-w))
    upper=[]; lower=[]
    for s in range(4):
        table = cut_bounds(7,2+s,12)
        upper.append(max(map(sum,table.values())))
        # For j <= -2 or >= 5 the volume difference alone is >= 19.
        v = 7*(1+s)
        vals = [2*max(0,13-5*j,v-12*j)+12*j-v for j in range(-1,5)]
        lower.append(min(vals))
        print('Lemma 3 s =',s,'j:(a,b) =',table,'m pair <=',upper[-1],
              'm single >=',lower[-1])
    require(upper==[18,13,8,3] and lower==[19,14,9,4])
    require(all(lo>up for lo,up in zip(lower,upper)))

def sharp_example():
    # A completely reduced table with H=3, f(P)=12 and m(P)=18.
    rows = [[6,5,4,4,0,0,0,0,0,0],
            [5,6,1,1,5,1,0,0,0,0],
            [0,0,2,2,4,2,2,2,3,2]]
    remaining = [12-sum(c)-9*(j>=5) for j,c in enumerate(zip(*rows))]
    for _ in range(9):
        row=[]; need=2
        for j,a in enumerate(remaining):
            q=min(need,a); need-=q; remaining[j]-=q; row.append(q+(j>=5))
        rows.append(row)
    require(len(rows)==12 and [sum(r) for r in rows]==[19]*3+[7]*9)
    require([sum(c) for c in zip(*rows)]==[12]*10)
    require(all(max(r)<=6 and r.count(6)<=1 for r in rows[:3]))
    totals=[a+b for a,b in zip(*rows[:2])]
    require(sum(min(7,x) for x in totals)-14-4==12)
    require(sum(min(x,12-x) for x in totals)==18)
    for t in range(1,10):
        for z in combinations(rows[3:],t):
            actual=sum(min(sum(c),7) for c in zip(*rows[:2],*z))-14-4-2*t
            require(actual>12)
    print("Sharp example H = 3, s = 0, f(P) = 12, m(P) = 18")
    for row in rows: print(*row)

def expected(case):
    profiles=[]
    for l in range(1,13):
        rrange = ({9:range(8,11),10:range(5,11),11:[10]} if case=="paired"
                  else {l:[11,12] for l in range(8,11)}).get(l,[])
        for r in rrange:
            s=25+2*l-r
            for m in range(1,7*l//6+1):
                if l==11 and m!=8:continue
                if 7*m<s or 5*m+s>7*l:continue
                for d in combos(range(1,8),m):
                    if sum(d)!=s or (l==11 and d.count(1)>1):continue
                    profiles.append((l,m,''.join(map(str,reversed(d)))))
    return profiles

def check_log(case, path, cumulative=True):
    seen=[]; nodes=defaultdict(int)
    for row in path.read_text().splitlines():
        if not row or row.startswith('PASS'): continue
        l,m,ds,n=row.split(); l,m,n=int(l),int(m),int(n)
        seen.append((l,m,ds))
        if cumulative:
            require(n>nodes[l,m])
            nodes[l,m]=n
        else:
            nodes[l,m]+=n
    require(Counter(seen)==Counter(expected(case)))
    counts=Counter(x[:2] for x in seen)
    print(path.name,'profiles',len(seen),'nodes',sum(nodes.values()))
    for k in sorted(counts):print(*k,counts[k],nodes[k])

if __name__=="__main__":
    values()
    sharp_example()
    light=Path(sys.argv[1])/'light'
    check_log('paired',light/'paired.cert')
    check_log('core',light/'core.cert')
    check_log('paired',Path(sys.argv[2]),False)
    print("PASS")
