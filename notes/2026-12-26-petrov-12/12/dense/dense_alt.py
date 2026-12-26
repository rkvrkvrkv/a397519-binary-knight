"""Second integer checker of dense proofs. No scipy, no generator imports.
Run: python3 -B dense_alt.py ../../petrov26/12/dense
"""
from itertools import combinations
from pathlib import Path
from sys import argv

def require(test):
    if not test:raise ValueError('invalid certificate')

def verify(h, lines):
    n={4:6,5:7,6:7,8:8}[h]
    p=[17 if i<h else 5 for i in range(n)]
    weak=((1<<n)-(1<<h)) if h in (4,5) else 0
    triples=[(1<<x)|(1<<y)|(1<<z) for x,y,z in combinations(range(n),3)]
    triples=[t for t in triples if (t&weak).bit_count()<=1]
    def covers(t,a,w):
        return (a&t).bit_count()>=w and not (a&weak&~t)
    single=[0]*(1<<n)
    for j,floor in enumerate(p):
        single[1<<j]=floor
    options=[]
    for t in triples:
        here=[]
        for w in [2,3]:
            for k in range(2*w-1,w-1,-1):
                price=(26 if w==2 else 42)-7*k
                for a in range(1<<n):
                    if a.bit_count()!=k or not covers(t,a,w):continue
                    if a&weak and (w==2 or k>h):continue
                    here.append((a,w,price))
        options.append(here)
    inequalities=list(combinations(range(n+1),2))
    count=0
    leaves=0
    depth=0
    margin=None
    def read(chosen):
        nonlocal count, leaves, depth, margin
        require(count<len(lines))
        row=lines[count];count+=1
        depth=max(depth,len(chosen))
        require(row and row[0] in (0,1))
        if row[0]==1:
            leaves+=1
            require(len(row)==1+len(chosen)+n and min(row)>=0)
            radii=row[-n:]+[0]
            delta=[-radii[i]-radii[j] for i,j in inequalities]
            slack=sum(x*y for x,y in zip(p,radii))
            for wt,(a,w,price) in zip(row[1:-n],chosen):
                slack-=price*wt
                for ix,(i,j) in enumerate(inequalities):
                    if ((a>>i)^(a>>j))&1:delta[ix]+=wt
            require(slack>0 and min(delta)>=0)
            margin=slack if margin is None else min(margin,slack)
            return
        require(len(row)==2 and 0<=row[1]<len(triples))
        t=triples[row[1]]
        require(not any(covers(t,a,w) for a,w,_ in chosen))
        # A nonminimal subset in an orbit has a selected vertex j and an
        # equivalent, unselected vertex i<j. Their transposition lowers it.
        swaps=[]
        for i,j in combinations(range(n),2):
            x=1<<i;y=1<<j
            if p[i]!=p[j] or bool(t&x)!=bool(t&y):continue
            if all(bool(x&b)==bool(y&b) for b,_,_ in chosen):
                swaps.append((x,y))
        for letter in options[row[1]]:
            a,w,price=letter
            if any(a&y and not a&x for x,y in swaps):continue
            for b,_,other in chosen:
                if single[a&b]>price+other:break
                if single[a&~b]+single[b&~a]>price+other:break
            else:
                read(chosen+[letter])
    read([])
    require(count==len(lines))
    return count,leaves,depth,margin

def main(root):
    for h in (4,5,6,8):
        table=[list(map(int,row.split())) for row in (root/f'{h}.cert').read_text().splitlines()]
        nodes,leaves,depth,margin=verify(h,table)
        print(h,'nodes',nodes,'leaves',leaves,'depth',depth,'min gap',margin)
        if h==4:
            first=next(i for i,r in enumerate(table) if r[0]==1)
            altered=table[:first]+[[1]+[0]*(len(table[first])-1)]+table[first+1:]
            for broken in (altered,table[:-1],table+[table[-1]]):
                try:verify(h,broken)
                except ValueError:continue
                raise ArithmeticError('bad proof passed')
            print('Rejected zeroed, truncated and extended proofs')
    print('PASS')

if __name__=='__main__':main(Path(argv[1]))
