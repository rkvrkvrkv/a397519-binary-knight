"""Canonical width cases for three arbitrary finite alphabets and q-m near 21."""
from catalog import *
from math import prod

def kinds(N):
 for k in range(5,N//3+1):
    for r in combinations_with_replacement(types(),k):
        cost=sum(t for t,h,u in r)
        if cost<20 or cost>N:continue
        if any(r>relabel(r,p) for p in permutations(AXES)):continue
        yield r
@lru_cache(None)
def alph(N):
 ans=[]
 for b in product(range(2,N//2+1),repeat=3):
    m=sum(b)-3
    if 7<=m and 2*m+3<=N and prod(b)>=m+N:
        ans.append(b)
 return tuple(ans)
def degree(ty,b):
 t,h,u=ty
 if t==7:return tuple(x-1 for x in b)
 return tuple(1+int(t==6 or t==4 and h==j or t==5 and h!=j) for j in AXES)

def spec(r,N):
 k=len(r)
 for b in alph(N):
    m=sum(b)-3;missing=prod(b)-m-N
    size=[degree(t,b) for t in r]
    if any(x>=b[j] for row in size for j,x in enumerate(row)):continue
    extra=N-sum(map(sum,size))-sum(int(t==7) for t,h,u in r)
    if extra<0:continue
    lift=[(i,j) for i,(t,h,u) in enumerate(r) for j in AXES if t!=7 and size[i][j]+1<b[j]]
    floors=[2*y-1 for y in b]
    if sum(max(0,x-sum(row[j] for row in size)) for j,x in enumerate(floors))>extra:continue
    for d in range(extra+1):
        for cells in combinations_with_replacement(lift,d):
            v=[list(x) for x in size]
            for i,j in cells:v[i][j]+=1
            if any(v[i][j]>=b[j] for i,j in cells):continue
            if any(r[i-1]==r[i] and v[i-1]>v[i] for i in range(1,k)):continue
            if any(sum(row[j] for row in v)<floors[j] for j in AXES):continue
            if any(t==4 and u==-1 and b[h]-v[i][h]>missing for i,(t,h,u) in enumerate(r)):continue
            counts=[0,0,0]
            for i,(t,h,u) in enumerate(r):
                if tuple(v[i])!=size[i]:continue
                if t not in (3,4):continue
                center=h if t==3 else -1 if u==-1 else 3-h-u
                for j in AXES:counts[j]+=int(j!=center)
            if any(counts[j]>(b[(j+1)%3]-1)*(b[(j+2)%3]-1) for j in AXES):continue
            yield b,tuple(map(tuple,v))

@lru_cache(None)
def supports(steps,b):
    vals={(0,)*b}
    for i,num in enumerate(steps):
        nxt=set()
        for v in vals:
            for ids in combinations(range(b),num):
                y=list(v)
                for j in ids:y[j]|=1<<i
                nxt.add(tuple(sorted(y)))
        vals=nxt
    return tuple(sorted(v for v in vals if all((a|c).bit_count()>=3 for a,c in combinations(v,2))))

@lru_cache(None)
def materialize(r,j,masks):
    g=[tuple(i for i in range(len(r)) if m>>i&1) for m in masks]
    base=directed(r,j,g)[1]
    out=[]
    for i,(t,h,u) in enumerate(r):
        seen=[m for m in masks if m>>i&1]
        if t==6 and len(seen)==2:
            out.append((seen[0]|seen[1],))
        else:out.append(base[i])
    return j,tuple(out)

# Equivalent support masks under permutations of identical rows.
@lru_cache(None)
def symmetries(r):
    blocks=[tuple(i for i,a in enumerate(r) if a==x) for x in sorted(set(r))]
    return tuple(sum(p,()) for p in product(*(permutations(B) for B in blocks)))
@lru_cache(None)
def relabels(r):
    ans=[]
    for perm in symmetries(r):
        a=[0]*(1<<len(r))
        for x in range(1,1<<len(r)):
            a[x]=a[x&(x-1)]|(1<<perm[(x&-x).bit_length()-1])
        ans.append(tuple(a))
    return tuple(ans)
@lru_cache(None)
def canonical(r,masks):
    return min(tuple(sorted(f[m] for m in masks)) for f in relabels(r))
@lru_cache(None)
def axis(r,j,step,b):
    return tuple(sorted(set(materialize(r,j,canonical(r,g)) for g in supports(step,b))))
@lru_cache(None)
def options(r,b,v):
    return tuple(sorted((axis(r,j,tuple(col),b[j]) for j,col in enumerate(zip(*v)) if b[j]>=3),key=len))

