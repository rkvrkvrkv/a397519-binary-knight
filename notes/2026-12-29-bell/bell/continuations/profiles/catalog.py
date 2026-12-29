"""Finite cases and signed tests for the three-setting binary-side criterion.
Python 3.10+, standard library only. No table of case counts is used as input.
"""
from itertools import combinations, combinations_with_replacement, product, permutations
from collections import Counter, defaultdict
from functools import lru_cache

AXES=range(3)

def types(axes=AXES):
    # Each entry is (cost or lower bound, special axis, strengthened axis).
    # For type 3 the special axis is the singleton side of the split.
    # Type 4 has one interior coordinate, type 5 one extreme coordinate.
    # Type 6 has three interior coordinates, type 7 has no ties.
    return ([(3,h,-1) for h in AXES]+
            [(4,h,j) for h in axes for j in [-1,0,1,2] if h!=j]+
            [(5,h,-1) for h in AXES]+[(6,-1,-1),(7,-1,-1)])

def relabel(r,p):
    return tuple(sorted((t,p[h] if h>=0 else -1,p[u] if u>=0 else -1)
                        for t,h,u in r))

def general():
    # The only unresolved effective cost in this part is 20.
    for k in (5,6):
        for r in combinations_with_replacement(types(),k):
            if sum(t for t,h,u in r)!=20:continue
            if all(r<=relabel(r,p) for p in permutations(AXES)):yield r

def mincounts(t,h,u):
    if t==3:return 1,1
    if t==4:return (2,1) if h==1 else (1,2)
    if t==5:return 2,2
    if t==7:return 2,4
    raise ValueError('row profile')

def profiles(r):
    # Enumerate all nondecreasing lists of (Y,Z) counts within equal row
    # types. The total cost is a lower bound on the sum of row dimensions.
    k=len(r)
    def add(i,counts,used):
        if i<k:
            ty=r[i]
            y0,z0=mincounts(*ty)
            for y in range(y0,3):
                for z in range(z0,5):
                    w=used+1+y+z+int(ty[0]==7)
                    if w+3*(k-i-1)>23:break
                    if i>0 and ty==r[i-1] and counts[-1]>(y,z):continue
                    yield from add(i+1,counts+((y,z),),w)
            return
        if sum(z for y,z in counts)<9:return
        # Pair interactions independent of their omitted third column.
        xy=xz=0
        for (t,h,u),(y,z) in zip(r,counts):
            if t==4 and u<0:
                # Every ordinary interior label gives a missing word.
                if (3-y if h==1 else 5-z)>23-used:return
            if (y,z)!=mincounts(t,h,u):continue
            if t==4 and u<0:xy+=1;xz+=1
            elif t==3 or t==4:
                centre=h if t==3 else 3-h-u
                xy+=int(centre!=2);xz+=int(centre!=1)
        if xy<=2 and xz<=4:yield counts
    yield from add(0,(),0)

def prism():
    # Setting 0 is binary so cannot be interior.
    rows=[a for a in types((1,2)) if a[0]!=6 and (a[0]!=5 or a[1]==0)]
    for k in (5,6,7):
        for r in combinations_with_replacement(rows,k):
            if sum(t for t,h,u in r)>23:continue
            data=list(profiles(r))
            if data:yield r,data

def directed(r,axis,graph):
    # Each item of graph is a label and lists exactly the rows for which
    # it is exceptional. Return all mandatory upper supports for this axis.
    out=[]
    for i,(t,h,u) in enumerate(r):
        own=[a for a in graph if i in a]
        if len(own)==1:
            pairs=[(own[0],b) for b in graph if i not in b]
        elif len(own)==2 and ((t==4 and h==axis) or (t==5 and h!=axis)):
            pairs=[tuple(own)]
        else:pairs=[]
        out.append(tuple(sorted(set(sum(1<<j for j in set(a+b)) for a,b in pairs))))
    return axis,tuple(out)

def star():
    # Width-four column with two rows having this interior column.
    # Three degree-two labels form a path. The last label is isolated.
    graph=((0,),(1,3),(2,4),(3,4))
    for other in product((1,2),repeat=3):
        r=tuple((4,h,-1) for h in other+(0,0))
        yield r,directed(r,0,graph)

def graphs(r,counts):
    # Width-five case. Verify the exceptional counts sum to nine first.
    if sum(z for y,z in counts)!=9:raise RuntimeError('unexpected Z size')
    k=len(r)
    for i,(y,z) in enumerate(counts):
        if z!=1:continue
        edges=list(combinations([j for j in range(k) if j!=i],2))
        for others in combinations(edges,4):
            g=((i,),)+others
            if all(sum(j in edge for edge in g)==counts[j][1] for j in range(k)):
                yield directed(r,2,g)


def variables(r):
    """Each variable is the row index, column, and sign of a width."""
    out=[]
    for i,(t,h,u) in enumerate(r):
        for j in AXES:
            if t==3:sign=[int(j!=h)]
            if t==4:sign=(0,1) if h==j else [int(j>3-h-j)]
            if t==5:sign=[0] if j==h else (0,1)
            if t==6:sign=(0,1)
            if t==7:sign=[0]  # formal sign for undivided width
            out.extend((i,j,s) for s in sign)
    return tuple(out)

def tests(r,direction=None):
    """A test is (selected row, positive axis, optional sign, support mask).
    Sign -1 uses two arbitrary tight extensions. A specified sign uses
    one extension and a fixed tie.
    """
    V=variables(r)
    for i,(t,h,u) in enumerate(r):
        for j in AXES:
            signs=[s for ii,jj,s in V if (ii,jj)==(i,j)]
            full=((1<<len(r))-1,)
            masks=full
            if direction and direction[0]==j:
                masks=direction[1][i] or full
            if t!=3 and (t!=4 or j==h):
                for mask in masks:yield (i,j,-1,mask)
            if t==7:continue
            for s in signs:
                for mask in masks if len(signs)==1 else full:
                    yield (i,j,s,mask)

def signed(r,test,var):
    """Signed coefficient at the selected row or a lower bound elsewhere.
    All signs use 0 for + and 1 for - in the variable indexing.
    """
    i,j,s,mask=test
    a,b,side=var
    if a!=i:return -int(b!=j or (mask>>a)&1)
    if b==j:return int(s<0 or side==s)
    if s<0:return -1
    t,h,u=r[i]
    if t==4 and u==j and b==h:return 0
    return -int(s!=side)

def key(r,direction=None):
    def encode(x):
        if isinstance(x,int):return str(x)
        return '('+','.join(encode(y) for y in x)+')'
    return encode(r)+(encode(direction) if direction else '')

# Integer coordinates: selected row potential SCALE, all other rows zero,
# three column potentials given directly by the certificate.
SCALE=10**8
def verify(r,direction,pieces):
    tests_list=list(tests(r,direction))
    V=variables(r)
    total=[0]*len(V)
    for p in pieces:
        if len(p)!=5 or not all(type(a) is int for a in p):
            raise RuntimeError('certificate syntax')
        t,mu,*q=p
        if t<0 or t>=len(tests_list) or mu<=0:raise RuntimeError('test index or weight')
        test=tests_list[t]
        i=test[0]
        for a,v in enumerate(V):
            pot=SCALE if i==v[0] else 0
            total[a]+=mu*signed(r,test,v)*(pot-q[v[1]])**2
    if min(total)<=0:raise RuntimeError('nonpositive certificate coefficient')
    return min(total)


def ternary():
    # All 27 words are tight in the remaining case. Five or six rows.
    # Exclude type 4 without a strengthened axis, as the exceptional
    # diagonal with any ordinary third label occurs.
    rows=[a for a in types() if a[0]!=4 or a[2]>=0]
    for k in (5,6):
        for r in combinations_with_replacement(rows,k):
            if sum(t for t,h,u in r)!=21:continue
            if all(r<=relabel(r,p) for p in permutations(AXES)):yield r

