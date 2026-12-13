"""Polynomial-in-length indexing of a maximum matching for a fixed support.
Standard library only. Symbols are integers. Computations use exact integers.
This is a proof implementation, not optimized for large alphabets.
"""
from collections import Counter, deque
from fractions import Fraction
from functools import lru_cache
from itertools import product, combinations
from math import prod, factorial

class Cell:
    def __init__(self, E):
        self.E = tuple(sorted(set(E)))
        self.x = tuple(sorted({x for x,y in self.E}))
        self.y = tuple(sorted({y for x,y in self.E}))
        self.a, self.b = len(self.x), len(self.y)
        if not self.E:
            raise ValueError('empty graph')

    @lru_cache(None)
    def flip(self):
        return Cell((v,u) for u,v in self.E)

def split(E):
    """Minimum expansion, largest minimizer. Exponential in alphabet only."""
    E = set(E)
    while E:
        X = sorted({x for x,y in E})
        best, U = 0, set()
        for k in range(1,len(X)+1):
            for v in combinations(X,k):
                ratio = Fraction(k,len({y for x,y in E if x in v}))
                if ratio>best: best,U=ratio,set()
                if ratio==best: U.update(v)
        V = {y for x,y in E if x in U}
        yield Cell((x,y) for x,y in E if x in U)
        E = {(x,y) for x,y in E if x not in U and y not in V}

def power(E,n):
    return [(tuple(x for x,y in e),tuple(y for x,y in e))
            for e in product(sorted(E),repeat=n)]

def integral_flow(C,s,t):
    # Edmonds-Karp with integer capacities. Store the residual graph.
    A,B = ('source',),('sink',)
    R = {}
    def add(x,y,z):
        R.setdefault(x,{})[y]=z
        R.setdefault(y,{})[x]=0
    for x in C.x:add(A,(0,x),s)
    for y in C.y:add((1,y),B,t)
    for x,y in C.E:add((0,x),(1,y),s)
    while True:
        prev={A:None}
        Q=deque([A])
        while Q and B not in prev:
            u=Q.popleft()
            for v,cap in R[u].items():
                if cap and v not in prev:
                    prev[v]=u;Q.append(v)
        if B not in prev:break
        v=B;z=s
        while v!=A:
            u=prev[v];z=min(z,R[u][v]);v=u
        v=B
        while v!=A:
            u=prev[v];R[u][v]-=z;R[v][u]+=z;v=u
    return [(x,y,R[(1,y)][(0,x)]) for x,y in C.E if R[(1,y)][(0,x)]]

class Port:
    """Inject [s] x X into [t] x Y via integral flow intervals."""
    def __init__(self, cells, indices, s,t):
        self.I=tuple(indices)
        C=Cell((tuple(x for x,y in z),tuple(y for x,y in z))
               for z in product(*(cells[i].E for i in self.I)))
        assert s*C.a<=t*C.b
        rows,cols=Counter(),Counter()
        self.blocks=[]
        for x,y,w in integral_flow(C,s,t):
            self.blocks.append((x,y,rows[x],cols[y],w))
            rows[x]+=w;cols[y]+=w
        assert all(rows[x]==s for x in C.x)
        assert all(cols[y]<=t for y in C.y)

    def transfer(self,word,state,inverse):
        z=tuple(word[i] for i in self.I)
        for x,y,l,r,w in self.blocks:
            if inverse:x,y,l,r=y,x,r,l
            if z==x and l<=state<l+w:
                for i,v in zip(self.I,y):word[i]=v
                return state-l+r
        raise ValueError('unused port')

def zero_blocks(cells):
    """Repeatedly remove a shortest nonempty balanced count vector."""
    pool={}
    for i,c in enumerate(cells):pool.setdefault(c,[]).append(i)
    keys=tuple(pool)
    while any(pool.values()):
        def candidates():
            for a in product(*(range(1+len(pool[key])) for key in keys)):
                if not any(a):continue
                if prod(c.a**k for k,c in zip(a,keys))==prod(c.b**k for k,c in zip(a,keys)):
                    yield (sum(a),a)
        _,a=min(candidates())
        yield [pool[c].pop() for k,c in zip(a,keys) for _ in range(k)]

def plan(cells):
    """Port schedule for one diagonal block. Local input side is smaller."""
    P,Q=prod(c.a for c in cells),prod(c.b for c in cells)
    assert P<=Q
    if P==Q:
        return [(I,1,1) for I in zero_blocks(cells)]
    up=[i for i,c in enumerate(cells) if c.a>c.b]
    down=[i for i,c in enumerate(cells) if c.a<c.b]
    flat=[([i],1,1) for i,c in enumerate(cells) if c.a==c.b]
    if not up:return flat+[([i],1,1) for i in down]
    def chunks(arr,L):
        return [arr[:L]]+[[i] for i in arr[L:]]
    L=1
    while True:
        if len(up)+len(down)<=2*L:
            return flat+[(up+down,1,1)]
        a=b=1;left=[];right=[]
        for I in chunks(up,L):
            x,y=prod(cells[i].a for i in I),prod(cells[i].b for i in I)
            v=(a*x+y-1)//y
            left.append((I,a,v));a=v
        for I in chunks(down,L):
            x,y=prod(cells[i].a for i in I),prod(cells[i].b for i in I)
            v=b*y//x
            right.append((I,v,b));b=v
        if a<=b:return flat+left+right[::-1]
        L*=2

def digit_unrank(alph,rank):
    z=[]
    for a in alph[::-1]:
        rank,i=divmod(rank,len(a));z.append(a[i])
    if rank:raise ValueError('bad rank')
    return tuple(reversed(z))

def digit_rank(alph,word):
    rank=0
    for a,z in zip(alph,word):rank=rank*len(a)+a.index(z)
    return rank

class Exact:
    def __init__(self,E,n):
        self.C=tuple(split(E));self.n=n
        if not self.C:raise ValueError('empty support')
        self.labels=[{x:j for j,c in enumerate(self.C) for x in getattr(c,s)} for s in ('x','y')]
        @lru_cache(None)
        def count(l,P,Q):
            if not l:return min(P,Q)
            return sum(count(l-1,P*c.a,Q*c.b) for c in self.C)
        self.count=count
        self.size=count(n,1,1)

    def locate(self,rank=None,labels=None):
        out=[];P=Q=1;skipped=0
        for i in range(self.n):
            for j,c in enumerate(self.C):
                v=self.count(self.n-i-1,P*c.a,Q*c.b)
                if (labels is None and rank<skipped+v) or (labels is not None and j==labels[i]):
                    P*=c.a;Q*=c.b;out.append(j);break
                skipped+=v
            else:raise ValueError('bad number or label')
        return tuple(out),skipped,P>Q

    @lru_cache(128)
    def table(self,labels,rev):
        cells=[self.C[j].flip() if rev else self.C[j] for j in labels]
        return [c.x for c in cells],[Port(cells,*p) for p in plan(cells)]

    def encode(self,rank):
        if not 0<=rank<self.size:raise ValueError('bad message')
        labels,offset,rev=self.locate(rank=rank)
        alph,ports=self.table(labels,rev)
        x=digit_unrank(alph,rank-offset);y=list(x);h=0
        for p in ports:h=p.transfer(y,h,False)
        assert h==0
        return (tuple(y),x) if rev else (x,tuple(y))

    def decode(self,word,side=1):
        if len(word)!=self.n:raise ValueError('length mismatch')
        try:labels=tuple(self.labels[side][x] for x in word)
        except KeyError:raise ValueError('unknown letter')
        _,offset,rev=self.locate(labels=labels)
        alph,ports=self.table(labels,rev)
        x=list(word);h=0
        if bool(side)!=rev:
            for p in ports[::-1]:h=p.transfer(x,h,True)
            if h:raise ValueError('unused initial state')
        return offset+digit_rank(alph,x)

def shift(z,s):
    return z[s:]+z[:s]

def multinomial(counts):
    return factorial(sum(counts))//prod(map(factorial,counts))

def unrank(counts,r):
    a=list(counts);p=multinomial(a);k=sum(a);word=[]
    if not 0<=r<p:raise ValueError('rank')
    while k:
        for i,h in enumerate(a):
            ways=p*h//k
            if r<ways:
                word.append(i);a[i]-=1;k-=1;p=ways;break
            r-=ways
    return word

def ranker(counts,z):
    a=list(counts);p=multinomial(a);k=sum(a);r=0
    for i in z:
        if not 0<=i<len(a) or not a[i]:raise ValueError('multiset')
        r+=p*sum(a[:i])//k;p=p*a[i]//k;a[i]-=1;k-=1
    if k:raise ValueError('incomplete multiset')
    return r

class Orbit:
    """Single orbit at length b*k. Optional transitive coordinate action."""
    def __init__(self,E,b,k,marked=True):
        self.b=b;self.k=k
        pairs=[(x,y) for x,y,f in integral_flow(Cell(power(E,b)),1,1)]
        self.phases=1
        self.detect=[{},{}]
        if marked:
            base=[(x,y) for x,y,f in integral_flow(Cell(E),1,1)]
            if b<2 or k<2 or len(base)<2:raise ValueError('marker prerequisites')
            self.phases=b
            marker=tuple((u,)*(b-1)+(v,) for u,v in zip(*base[:2]))
            self.detect=[{shift(z,s):s for s in range(b)} for z in marker]
            pairs=[p for p in pairs if all(p[j] not in self.detect[j] for j in (0,1))]
            if not pairs:raise ValueError('block too small for marker')
        z,w=divmod(k-int(marked),len(pairs))
        self.counts=[z+int(i<w) for i in range(len(pairs))]
        if marked:pairs.append(marker);self.counts.append(1)
        self.pairs=pairs
        self.lookup=[{p[j]:i for i,p in enumerate(pairs)} for j in (0,1)]
        self.size=multinomial(self.counts)*self.phases

    def encode(self,r):
        q,s=divmod(r,self.phases)
        ids=unrank(self.counts,q)
        return tuple(sum((shift(self.pairs[i][j],s) for i in ids),()) for j in (0,1))

    def decode(self,word,j):
        if len(word)!=self.k*self.b:raise ValueError('length')
        blocks=[word[i:i+self.b] for i in range(0,len(word),self.b)]
        phases=[self.detect[j][z] for z in blocks if z in self.detect[j]]
        if len(phases)!=int(self.phases>1):raise ValueError('marker')
        s=phases[0] if phases else 0
        idx=[self.lookup[j][shift(z,-s)] for z in blocks]
        return ranker(self.counts,idx)*self.phases+s
