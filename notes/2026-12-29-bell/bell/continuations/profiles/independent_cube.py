"""Independent exact audit of Bell-Ternary and Bell-Triad.

Only the two JSON certificates are used from their package. This script
does not import code from those verifiers. The seven triple signatures
are exactly those obtained by the independent cones333.cpp test.
Run with Python 3.10+ and name the directory containing the two JSON files.
"""
import sys,json,math
from pathlib import Path
from itertools import product,combinations
from fractions import Fraction as Fr
from collections import Counter
from functools import lru_cache
from time import process_time

P=tuple(product(range(3),repeat=3))
PATTERNS=(
  ((1,2,4),(3,5,6),(3,5,6)), ((1,2,5),(1,3,6),(3,5,6)),
  ((1,2,5),(3,5,4),(3,5,6)), ((1,3,5),(1,3,6),(1,6,3)),
  ((1,3,6),(1,3,6),(1,6,3)), ((1,3,6),(1,6,3),(3,1,6)),
  ((1,3,6),(1,6,3),(3,3,4)))
def inner(x,y):
    return sum(a*b for a,b in zip(x,y,strict=True))
def plus(*xs):
    return tuple(map(sum,zip(*xs,strict=True)))
def neg(x):
    return tuple(-v for v in x)
def sub(x,y):
    return plus(x,neg(y))
def basis_vector(i,d):
    return tuple(int(k==i) for k in range(d))
def primitive(v):
    g=math.gcd(*v)
    assert g
    return tuple(t//g for t in v)
def rank(vectors):
    piv={}
    for v in vectors:
        while any(v):
            j=next(k for k,x in enumerate(v) if x)
            if j not in piv:
                piv[j]=v
                break
            q=piv[j]
            v=tuple(q[j]*a-v[j]*b for a,b in zip(v,q))
    return len(piv)
def orthant(signs):
    d=len(signs)
    R=tuple(tuple(signs[i]*int(i==j) for j in range(d)) for i in range(d))
    return R,R
def halve(R,H,f):
    """Split by f, with edges decided by active constraint rank."""
    products={r:inner(r,f) for r in R}
    p=[r for r in R if products[r]>0]
    m=[r for r in R if products[r]<0]
    if not p:
        return None,(R,H) if m else None
    if not m:return (R,H),None
    d=len(f)
    common={r for r in R if not products[r]}
    active={r:{h for h in H if not inner(h,r)} for r in p+m}
    for a,b in product(p,m):
        equations=active[a]&active[b]
        if len(equations)>=d-2 and rank(equations)==d-2:
            x=primitive(tuple(products[a]*v-products[b]*u for u,v in zip(a,b)))
            assert not inner(x,f)
            common.add(x)
    A=tuple(sorted(common|set(p)))
    B=tuple(sorted(common|set(m)))
    assert rank(A)==rank(B)==d
    return (A,H+(f,)),(B,H+(neg(f),))
def chambers(node,forms):
    if not node:return
    for i,f in enumerate(forms):
        sign={int(inner(r,f)>0)-int(inner(r,f)<0) for r in node[0]}
        if 1 in sign and -1 in sign:
            for child in halve(*node,f):
                yield from chambers(child,forms[i+1:])
            return
    yield tuple(sorted(node[0]))

def binary_types():
    ways=set()
    for l in product(range(-2,3),repeat=3):
        ways.add(min(tuple(sorted(l)),tuple(sorted(-v for v in l))))
    return sorted(ways)+[(7,7,7)]
def binary_data(shape):
    free=shape[0]==7
    d=7 if free else sum(2-int(abs(j)==1) for j in shape)
    zero=(0,)*d
    k=0;levels=[]
    for j in shape:
        g=basis_vector(k,d);k+=1
        if abs(j)==1:
            v=(zero,zero,g)
        else:
            h=basis_vector(k,d);k+=1
            v=(zero,g,plus(g,h)) if j else (neg(g),zero,h)
        if j<0:v=tuple(neg(x) for x in reversed(v))
        levels.append(v)
    assert k==d-int(free)
    raw=[plus(*(levels[j][p[j]] for j in range(3))) for p in P]
    cost=[sub(v,basis_vector(k,d)) for v in raw]
    necessary=[]
    for j in range(3):
        if free or any(levels[j][2]):
            z=tuple(2*int(h==j) for h in range(3))
            necessary.append(neg(cost[P.index(z)]))
        if free or any(levels[j][0]):
            z=tuple(2*int(h!=j) for h in range(3))
            necessary.append(cost[P.index(z)])
    node=orthant((1,)*d)
    for f in necessary:
        if node:node=halve(*node,f)[0]
    forms=tuple(sorted({primitive(v) for v in raw if any(v)})) if not free else tuple(cost)
    for rays in chambers(node,forms):
        answers=[]
        for c in cost:
            value=inner(c,plus(*rays))
            answers.append(({0} if value<0 else {1} if value>0 else {0,1}))
        yield rays,d,[cost,[zero]*27],answers

def triangle_data(pattern):
    # Canonical nullspace of the 14 edge coefficients by full RREF.
    masks=[{i for i,p in enumerate(P) if all(pattern[j][e]&(1<<p[j]) for j in range(3))} for e in range(3)]
    X=[(1,)+tuple(int(b==a) for b in p for a in (1,2)) for p in P]
    rows=[]
    for e in range(3):
        for v in masks[e]:
            w=X[v]
            y=(w+(0,)*7,(0,)*7+w,neg(w+w))[e]
            rows.append(list(map(Fr,y)))
    piv=[]
    for j in range(14):
        i=len(piv)
        z=next((k for k in range(i,len(rows)) if rows[k][j]),None)
        if z is None:continue
        piv.append(j)
        rows[i],rows[z]=rows[z],rows[i]
        rows[i]=[x/rows[i][j] for x in rows[i]]
        for k in range(len(rows)):
            if k!=i and rows[k][j]:
                rows[k]=[a-rows[k][j]*b for a,b in zip(rows[k],rows[i])]
    assert len(piv)==9
    null=[]
    for j in sorted(set(range(14))-set(piv)):
        r=[Fr(j==k) for k in range(14)]
        for i,k in enumerate(piv):r[k]=-rows[i][j]
        z=math.lcm(*(x.denominator for x in r))
        null.append(tuple(int(x*z) for x in r))
    # Work directly with the three answer costs anchored at answer 2.
    A=[tuple(inner(x,n[:7]) for n in null) for x in X]
    B=[tuple(inner(x,n[7:]) for n in null) for x in X]
    C=[[plus(a,b) for a,b in zip(A,B)],B,[(0,)*5]*27]
    pair={}
    for a,b in combinations(range(3),2):
        pair[a,b]=pair[b,a]=masks[({0,1},{1,2},{0,2}).index({a,b})]
    req={}
    for t in range(27):
        for a in range(3):
            V=[]
            for b in range(3):
                if a==b:continue
                x=sub(C[b][t],C[a][t])
                if t in pair[a,b]:assert not any(x)
                else:V.append(x)
            req[t,a]=tuple(V)
    # All these sets of alternatives must have a possible witness.
    targets=[]
    for a,j,l in product(range(3),repeat=3):
        targets.append([req[t,a] for t,p in enumerate(P) if p[j]==l])
        if pattern[j][a]&(1<<l):
            targets.append([req[t,a]+req[t,(a+1)%3] for t in masks[a] if P[t][j]==l])
    planes=tuple(sorted({min(primitive(f),neg(primitive(f))) for lists in req.values() for f in lists if any(f)}))
    def visit(node):
        R,H=node
        @lru_cache(None)
        def status(f):
            w=[inner(f,r) for r in R]
            return -1 if max(w)<=0 else 1 if min(w)>=0 else 0
        people=0
        for t in range(27):
            if not any(all(status(f)>=0 for f in req[t,a]) for a in range(3)):
                people+=1
                if people>1:return
        choice=None
        for witness in targets:
            possible=[];hold=False
            for terms in witness:
                st=[status(f) for f in terms]
                if -1 in st:continue
                if 0 not in st:hold=True;break
                possible.append([f for f in terms if not status(f)])
            if hold:continue
            if not possible:return
            cnt=Counter(f for terms in possible for f in terms)
            cand=min((len(possible),-n,f) for f,n in cnt.items())
            if choice is None or cand<choice:choice=cand
        if choice is not None:
            for child in halve(R,H,choice[2]):
                assert child is not None
                yield from visit(child)
            return
        for rays in chambers(node,planes):
            ref=plus(*rays)
            usable=[{a for a in range(3) if all(inner(f,ref)>0 for f in req[t,a])} for t in range(27)]
            if sum(not A for A in usable)<=1:
                assert all(usable)
                for t,answers in enumerate(usable):
                    y=[inner(c[t],ref) for c in C]
                    assert answers<={i for i,v in enumerate(y) if v==min(y)}
                yield rays,5,C,usable
    for signs in product((1,-1),repeat=5):
        yield from visit(orthant(signs))


# Direct scalar evaluation of each selected tangent at each generating ray.
SCALE=10**6
IDX=tuple(range(27))
PAIRLIST=list(combinations(IDX,2))
WEIGHTS=[]
for hole in range(28):
    f=[]
    for i,p in enumerate(P):
        if hole==27:u=1
        elif hole==i:u=0
        else:u=1+int(all(a!=b for a,b in zip(p,P[hole])))
        f.append(u)
    WEIGHTS.append([f[i]*f[j] for i,j in PAIRLIST])
F={3:500,4:200,5:60,6:0,7:-100}
H={3:490,4:24,5:-67,6:-230,7:-230}
margin={}; scores=Counter(); actual=Counter()
def check_score(R,C,d,cert,answers,pattern):
    n=len(C);k=len(R)
    # Values of all answer contrasts on each axis separately.
    table={}
    for a,b in product(range(n),repeat=2):
        for j in range(3):
            axis=[P.index(tuple(l*int(i==j) for i in range(3))) for l in range(3)]
            vals=[sub(C[a][i],C[b][i]) for i in axis]
            table[a,b,j]=vals
    width=[]
    for r in R:
        x=0
        for j in range(3):
            ranges=[]
            for a,b in combinations(range(n),2):
                u=[inner(w,r) for w in table[a,b,j]]
                ranges.append(max(u)-min(u))
            x+=max(ranges)
        assert x>0
        width.append(x)
    summed=plus(*R)
    # Use all formal choices at a word, even if inconsistent. This
    # reproduces the conservative extra cases of the supplied check.
    zero=(0,)*k
    data=[]; used=[]
    for idx,(i,t) in enumerate(PAIRLIST):
        terms=[[],[],[]]
        for a,b in product(sorted(answers[i]),sorted(answers[t])):
            if a==b:
                for q in terms:q.append(None)
                continue
            X=[sub(table[a,b,j][P[t][j]],table[a,b,j][P[i][j]]) for j in range(3)]
            total=plus(*X)
            assert total==sub(sub(C[a][t],C[b][t]),sub(C[a][i],C[b][i]))
            if inner(total,summed)==0:
                assert all(not any(x) for x in X)
                for q in terms:q.append(None)
                continue
            assert inner(total,summed)>0
            denom=[inner(total,r) for r in R]
            assert min(denom)>=0
            for j,x in enumerate(X):
                terms[j].append((x,total,tuple(inner(x,r) for r in R),denom))
        if all(all(v is None for v in q) for q in terms):continue
        data.append(terms);used.append(idx)
    @lru_cache(None)
    def tangents(ref):
        assert len(ref)==d and all(type(x)==int for x in ref)
        result=[]
        for terms in data:
            w=[0]*k
            for q in terms:
                best=None
                for item in q:
                    if item is None:
                        value=0
                        v=zero
                    else:
                        x,t,xr,tr=item
                        z=inner(x,ref);den=inner(t,ref)
                        assert den>0
                        b=(2*SCALE*z+den)//(2*den)
                        linear=(2*b-SCALE)*SCALE
                        square=b*b
                        value=linear*z-square*den
                        if best is not None and value<=best:continue
                        v=tuple(linear*xr[q0]-square*tr[q0] for q0 in range(k))
                    if best is None or value>best:
                        best=value
                        win=v
                for a in range(k):w[a]+=win[a]
            result.append(w)
        return result

    for hole in range(28):
        if n==3:
            refs=cert[str(hole)]
            target=60 if hole==27 else 0
        else:
            refs=[(cert.get(str(hole),cert['default']),1)]
            target=(F if hole==27 else H)[d]
        den=sum(t for r,t in refs)
        assert den>0 and all(type(t)==int and t>=0 for r,t in refs)
        values=[0]*k
        for vec,t in refs:
            selected=tangents(tuple(vec))
            for i,wr in zip(used,selected):
                coeff=t*WEIGHTS[hole][i]
                for a in range(k):values[a]+=coeff*wr[a]
        label=n,d,hole==27
        for a,v in enumerate(values):
            delta=10*v-den*width[a]*SCALE*SCALE*target
            assert delta>0,(label,hole,a,delta)
            gap=Fr(delta,den*width[a]*SCALE*SCALE*10)
            if label not in margin or gap<margin[label]:margin[label]=gap
        scores[n]+=1

    if n==3:
        # Separately count chambers retaining rank, projections, and
        # complete actual minima if one does use the whole allowed domain.
        X=[(1,)+tuple(int(l==v) for v in p for l in (1,2)) for p in P]
        val=[[inner(c[i],summed) for c in C] for i in IDX]
        for hole in range(28):
            Y=[i for i in IDX if i!=hole]
            A=[{j for j,q in enumerate(v) if q==min(v)} for v in val]
            if any(A[i]!=answers[i] for i in Y):continue
            if any(rank([X[i] for i in Y if a in A[i]])!=7 for a in range(3)):continue
            eq=[];ok=True
            for a,b in ((0,1),(1,2),(2,0)):
                tie=[i for i in Y if {a,b}<=A[i]]
                for j in range(3):
                    if sum(1<<l for l in {P[i][j] for i in tie})!=pattern[j][a]:ok=False
                for i in tie:
                    eq.append(tuple((int(a==h)-int(b==h))*x for h in (0,1) for x in X[i]))
            if ok and rank(eq)==9:
                actual[pattern,hole==27]+=1
    tangents.cache_clear()


def run(which,score=True):
    src=Path(sys.argv[1])/('planes3.json' if which else 'planes.json')
    db=json.loads(src.read_text())
    counts=Counter();nr=0
    for typ in PATTERNS if which else binary_types():
        for R,d,C,answers in (triangle_data if which else binary_data)(typ):
            key=str((typ,list(R))) if which else str(typ)+'/'+','.join('.'.join(str(x) for x in r) for r in R)
            cert=db.pop(key)
            counts[typ if which else d]+=1
            nr+=len(R)
            if score:check_score(R,C,d,cert,answers,typ)
    assert not db
    print('triple' if which else 'binary',dict(counts),'cones',sum(counts.values()),'rays',nr,'time',round(process_time(),2),flush=True)

if __name__=='__main__':
    if not __debug__:raise RuntimeError("run with assertions enabled")
    run(False)
    run(True)

    print("score checks",dict(scores))
    for label,gap in sorted(margin.items()):print("excess",label,str(gap))
    for typ in PATTERNS:print("eligible after exact rank test",typ,actual[typ,True],actual[typ,False])
    print("PASS")
