"""Necessary row patterns for (2,4,4) with a binary first party.
Types as in catalog.py except that a type-5 row may specify both line states.
A missing state code -1 at type 5 means these tests are intentionally omitted.
Column indices are X=0, Y=1, Z=2. Pair counts use the index of the omitted column.
"""
from frontier import *
def kinds244():
    kinds=[ty for ty in types((1,2)) if ty[0]!=6 and (ty[0]!=5 or ty[1]==0)]
    for k in range(5,9):
       for r in combinations_with_replacement(kinds,k):
           cost=sum(t+(t==7) for t,h,u in r)
           if cost<20 or cost>25:continue
           if r<=relabel(r,(0,2,1)):yield r
def profile(r,N=25):
 k=len(r)
 for b in [(2,4,4)]:
    size=[degree(t,b) for t in r]
    if any(x>=b[j] for row in size for j,x in enumerate(row)):continue
    extra=N-sum(map(sum,size))-sum(int(t==7) for t,h,u in r)
    if extra<0:continue
    # A charge-three row centered on X always contributes both X pairs.
    if sum(t==3 and h==0 for t,h,u in r)>3:continue
    # Each increment above the minimum may destroy at most two contributions.
    if k-sum(t in (5,7) for t,h,u in r)+sum(t==3 and h==0 for t,h,u in r)>6+2*extra:continue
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
            miss=min(2,extra-d)
            if any(t==4 and u==-1 and b[h]-v[i][h]>miss for i,(t,h,u) in enumerate(r)):continue
            # All rows t3 with singleton count one, and t4 with
            # extreme counts one, give contributions to XY and XZ.
            counts=[0,0,0]
            for i,(t,h,u) in enumerate(r):
                if t==3 and v[i][h]==1:
                    for j in AXES:counts[j]+=int(j!=h)
                if t==4 and v[i][3-h]==1:
                    if u<0:
                        counts[h]+=1
                        if v[i][h]==2:
                            for j in AXES:counts[j]+=int(j!=h)
                    else:
                        center=3-h-u
                        for j in AXES:counts[j]+=int(j!=center)
            if max(counts[1:])>3:continue
            yield b,tuple(map(tuple,v)),miss,tuple(counts)

def refine(r,v,miss,counts):
    # State 0 absent, 1 X smaller than the chosen minimum magnitude, 2 larger.
    J=[i for i,(t,h,u) in enumerate(r) if t==5]
    def rec(pos,rows,c,prefix):
        if pos==len(J):
            yield tuple(rows)
            return
        i=J[pos]
        for sy,sz in product(range(3),repeat=2):
            if (sy==0)*(4-v[i][2])+(sz==0)*(4-v[i][1])>miss:continue
            code=sy*3+sz
            if pos and v[i]==v[J[pos-1]] and code<prefix:continue
            a=list(c)
            if sy==2 and v[i][2]==2:a[1]+=1
            if sz==2 and v[i][1]==2:a[2]+=1
            if max(a[1:])>3:continue
            rows[i]=(5,0,code)
            yield from rec(pos+1,rows,a,code)
    yield from rec(0,list(r),counts,-1)


import catalog as standard
def tests(r,direction=None):
    # Test code 2 or 3 gives +a,-m_Y or +a,-m_Z. Code 4 reverses signs.
    yield from standard.tests(r,direction)
    for i,(t,h,u) in enumerate(r):
        if t!=5 or u<0:continue
        for j,s in enumerate(divmod(u,3),1):
            if s==1:yield (i,0,1+j,(1<<len(r))-1)
            if s==2:yield (i,j,4,(1<<len(r))-1)
def signed(r,test,var):
    i,j,s,m=test
    if s<2:return standard.signed(r,test,var)
    a,b,v=var
    if a!=i:return -1
    if s==4:
        if b==0:return -1
        return int(b==j and v==1)
    if b==0:return 1
    return -int(b==s-1 and v==1)
def verify(r,direction,pieces):
    V=variables(r);T=list(tests(r,direction))
    v=[0]*len(V)
    for piece in pieces:
        if len(piece)!=5 or any(type(a)!=int for a in piece):raise RuntimeError('bad record')
        n,w,*Q=piece
        if not 0<=n<len(T) or w<=0:raise RuntimeError('bad test')
        test=T[n]
        for j,row in enumerate(V):
            v[j]+=w*signed(r,test,row)*(SCALE*(row[0]==test[0])-Q[row[1]])**2
    if min(v)<=0:raise RuntimeError('bad certificate')
    return min(v)

def refined(r,v,miss,c):
    for alt in refine(r,v,miss,c):
        yield tuple(zip(*sorted(zip(alt,v))))


# A mask on the four labels is permuted by renaming its bit positions.
LABEL_PERM=tuple(tuple(sum(1<<j for j in range(4) if (x>>p[j])&1)
                       for x in range(16)) for p in permutations(range(4)))

@lru_cache(None)
def canon244(r,masks):
    if len(symmetries(r))<=24:return canonical(r,masks)
    # For large row symmetry groups, permute labels and sort within row types.
    # The upper bits record a row block, the low four encode its label set.
    labels=[sum(1<<j for j in range(4) if (masks[j]>>i)&1) for i in range(len(r))]
    base=[16*r.index(t) for t in r]
    result=min(sorted(b+p[x] for b,x in zip(base,labels)) for p in LABEL_PERM)
    return tuple(sorted(sum(1<<i for i,x in enumerate(result) if x>>j&1) for j in range(4)))
@lru_cache(None)
def axis244(r,j,step):
    return tuple(sorted(set(materialize(r,j,canon244(r,g)) for g in supports(step,4))))
def options244(r,v):
    return tuple(sorted((axis244(r,j,tuple(x[j] for x in v)) for j in (1,2)),key=len))


def forbidden(r,v,miss):
    # Distinct varying columns mean lines intersect in at most one word.
    forced=set()
    for i,(t,h,u) in enumerate(r):
        if t==4 and u<0:forced.add((i,h))
        if t==5 and u>=0:
            sy,sz=divmod(u,3)
            if sy==0:forced.add((i,2))
            if sz==0:forced.add((i,1))
    long=set(j for i,j in forced if 4-v[i][j]>=2)
    if len(long)>1 and miss<=2:return True
    return False
