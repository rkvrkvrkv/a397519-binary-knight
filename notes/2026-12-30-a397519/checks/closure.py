"""Exact finite certificate for Theorem 21. A one denotes a displayed zero.
All states other than -1 accept. No floating-point tests or external packages.
"""
from functools import lru_cache
from collections import defaultdict
from itertools import product

B=[(1,2),(3,4),(5,-1),(6,7),(8,-1),(7,7),(6,9),(10,-1),(9,9),
   (11,-1),(12,9),(13,9),(14,-1),(15,2),(16,9),(3,9),(6,4)]
# Copies of states 0,1,3 for the special initialization of the first hit.
B += [(18,2),(19,4),(6,7)]
LIMIT, BAND = 26, 12

def counter(i,h,b):
    if i>=17:
        return (3,1,1)[i-17] if b else -8
    if not b:
        return max(-8,h-1)
    return max(-1,h+6 if h%2 else h-1)

def forced(u,left):
    # Seven columns of parent. The right end is the least significant bit.
    return not(u&2) and bool(u&17) and (left or not(u&32) and bool(u&68))

def base():
    """Compare the old boundary rule (no B test) with B and bound three."""
    q=[(0,17,-8)]
    seen=set(q)
    for i,c,x in q:
        for b in (0,1):
            j=B[i][b]
            y=counter(c,x,b)
            if y>3:
                continue
            assert j>=0
            k=B[c][b]
            assert k>=0
            state=(j,k,y)
            if state not in seen:
                seen.add(state)
                q.append(state)
    print("base states",len(q))

def site(u,p,d):
    """Test a closed consequence on the 9-bit input of centre p.
    d=0 tests the stronger of deletion and closure, d=4 is deletion.
    """
    def hit(q,a):
        return any(q+b>=0 and u>>(4-(q-p)-b)&1 for b in (-a,a))
    def contained(q,e,a):
        return all(r<0 or hit(r,a) for r in (q-e,q+e))
    return [contained(p,1,1) and contained(p,2,2),
            not hit(p,2) and contained(p,1,2),
            not hit(p,1) and contained(p,2,2),
            contained(p,1,2) and contained(p,2,1),bool(u&16)][d]

def upper(d):
    root=(0,0,0,-4)
    q=[root]
    seen={root}
    for i,j,u,p in q:
        for c,m in enumerate(B[i]):
            if m<0:
                continue
            v=2*u+c
            for b in range(1+bool(p>=0 and site(v,p,d))):
                k=B[j][b] if p>=0 else j
                assert k>=0,(i,j,v,p,d)
                s=m,k,v%256,min(4,p+1)
                if s not in seen:
                    seen.add(s)
                    q.append(s)
    print("upper rule",d,"states",len(q))

@lru_cache(None)
def move(i,u,w,b,left,first):
    """Operators G at j+3 from the parent and G at j from the relay."""
    ans=[]
    for c,j in enumerate(B[i]):
        if j<0:
            continue
        U=u*2+c
        for a in range(1+forced(U,first)):
            W=w*2+a
            if b and not forced(W,left):
                continue
            if W&3==3:  # an optional restriction, only removes choices
                continue
            ans.append((c,j,U%64,W%64))
    return ans

def clip(v):
    return min(v,LIMIT+(v-LIMIT)%2)

@lru_cache(None)
def transitions(t,b):
    i,v,d=t
    j=B[i][b]
    if j<0:
        return ()
    # x is the target counter; z=2m+1-x. Enumerate all changes of
    # clipped labels. A large z can be replaced by LIMIT in the parent
    # feasibility test, where the parent offset never exceeds BAND+6.
    xs=[v] if v<LIMIT else [v,v+2]
    zs=[d] if d<LIMIT else [d,d+2,d+4,d+6]
    result=set()
    for x,z in product(xs,zs):
        y=counter(i,x,b)
        if z+x>=5 and z+x>=y:
            result.add(((j,clip(y),clip(z+x-y)),x,y,min(LIMIT,z)))
    return sorted(result)

def advance(src,x,y,z,b,left=False,first=False):
    dst={}
    for (i,u,w,p),h in src:
        H=x+h
        assert H%2==p and -BAND<=h<=BAND
        for c,j,U,W in move(i,u,w,b,left,first):
            nh=counter(i,H,c)
            if nh>z+x-2 or nh>y+BAND:
                continue
            if nh<y-BAND:
                nh=y-BAND+(nh-y+BAND)%2
            # Rounding can be done without violating the parent cap.
            assert nh<=z+x-2
            key=(j,U,W,nh%2)
            if key not in dst or dst[key]>nh-y:
                dst[key]=nh-y
    return tuple(sorted(dst.items()))

def initial():
    # Bound 3 on all initial parent prefixes suffices for every m>=2.
    start=(((17,0,0,0),0),)
    for step in range(6):
        if step<3:
            d={}
            for (i,u,w,p),h in start:
                for c,j in enumerate(B[i]):
                    if j>=0:
                        q=counter(i,-8+h,c)
                        if q<=3:
                            d[(j,u*2+c,0,q%2)]=q+8
            start=tuple(sorted(d.items()))
        else:
            start=advance(start,-8,-8,13,0,False,step==3)
    return start

def lower():
    q=[]
    states=defaultdict(list)
    transitions_used=0
    def add(t,s):
        assert s
        obj=dict(s)
        # A previously checked worse list is enough. Never combine entries
        # of different target words. A larger upper bound is worse.
        if any(all(k in obj and obj[k]<=v for k,v in old) for old in states[t]):
            return
        states[t].append(s)
        q.append((t,s))
    start=initial()
    for m in range(2,2*LIMIT+1):
        add((17,-8,clip(2*m+9)),start)
    for t,s in q:
        for b in (0,1):
            for new,x,y,z in transitions(t,b):
                transitions_used+=1
                add(new,advance(s,x,y,z,b,t[0]==17))
    print("two-step",len(start),"initial entries",len(q),"lists",
          len(states),"target states",transitions_used,"edges")

def eigen():
    # Apply the integer matrix to the ones vector, check both inequalities.
    v=[1]*17+[0]
    for _ in range(220):
        v=[v[i]+v[j] for i,j in B[:17]]+[0]
    low=15754438227789329
    for s,(i,j) in enumerate(B[:17]):
        assert low*v[s]<10**16*(v[i]+v[j])<(low+1)*v[s]
    print("growth",low,"to",low+1,"over 10^16")
    # determinant of tI-B by trace recursion, low to high for B^p
    mat=[[int(i==j) for j in range(17)] for i in range(17)]
    trace=[0]
    for p in range(17):
        mat=[[sum(mat[s][i] for s in row if s>=0) for i in range(17)]
             for row in B[:17]]
        trace.append(sum(mat[j][j] for j in range(17)))
    poly=[1]
    for p in range(1,18):
        term=-sum(trace[j]*poly[p-j] for j in range(1,p+1))
        assert not term%p
        poly.append(term//p)
    core=[1,-2,1,0,-1,2,-3,0,3,-6,9,-12,6]
    assert poly==[x+y for x,y in zip(core+[0],[0]+core)]+[0]*4
    print("characteristic polynomial, decreasing order",poly)

def words(n):
    rows=[(0,0)]
    for j in range(n):
        rows=[(w+(b<<j),B[i][b]) for w,i in rows for b in (0,1) if B[i][b]>=0]
    return {w for w,_ in rows}

def old(w):
    # Direct physical starts, independent of the debt counter.
    prev=None
    for i in range(w.bit_length()):
        if not (w>>i)&1:
            continue
        def usable(a):
            if a<0:return False
            if prev is None:return True
            return a>=prev+(7 if (a-prev)%2 else 0)
        prev=next((a for a in (i-3,i-1,i+1) if usable(a)),None)
        if prev is None:return False
    return True

def neighbors(w,d):
    return (w<<d)|(w>>d)

def next_word(w):
    # Python's unbounded bit complement, operations on the half-line
    att=neighbors(w,2)
    return ~att & ~neighbors(~att,1)

def image(rows,n):
    got=set()
    for w in rows:
        mask=next_word(w)&((1<<n)-1)
        s=mask
        while s:
            got.add(s)
            s=(s-1)&mask
    return got|{0}

def finite():
    for k in (13,16,19,21):
        # Exhaustive verification with the direct half-line test.
        init={x for x in words(k+6) if old(x)}
        first=image(init,k+3)
        second=image(first,k)
        full=words(k)
        lowmask=(1<<k)-1
        starting={x&lowmask for x in init}
        assert starting <= {y&lowmask for y in first} <= second <= full
        if k<=19:assert second==full
        print("width",k,"old",len(starting),"one step",len({y&lowmask for y in first}),
              "two",len(second),"automaton",len(full))
    for k in (12,15,18):
        all_old={x for x in range(1<<k) if old(x)}
        assert all_old<=(words(k))
    target=sum(1<<i for i in (3,8,15,18))
    par=sum(1<<i for i in (0,2,7,9,12,14,19,21))
    grand=sum(1<<i for i in (1,3,6,8,13,15,20,22))
    assert old(grand) and not par&~next_word(grand)
    assert not old(par) and not old(target) and not target&~next_word(par)
    assert not any(old(x) and not target&~next_word(x) for x in words(22))
    small=sum(1<<i for i in (2,9,12))
    base13=sum(1<<i for i in (1,3,6,8,13,15))
    assert old(base13) and not small&~next_word(base13) and not old(small)
    assert target in words(19)
    missing=sum(1<<i for i in (3,6,9))
    assert missing not in words(10)
    print("direct example",par,target,"PASS")

if __name__=="__main__":
    import sys
    base()
    for d in range(5):upper(d)
    lower()
    eigen()
    finite()


