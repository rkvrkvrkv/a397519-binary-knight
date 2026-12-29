from triple import *
from check import WT,D
from itertools import combinations
def mat(C,t,u):
    x=[]
    for j in range(3):
        v=list(P[t]);v[j]=P[u][j]
        x.append(add(C[P.index(tuple(v))],neg(C[t])))
    return x
def setup(C,Q,rays):
    ref=add(*rays)
    AA=atoms(Q,C)
    dom=[[e for e,A in enumerate(AA) if all(dot(f,ref)>0 for f in A[i])] for i in range(27)]
    missing=[i for i in range(27) if not dom[i]]
    d=len(ref);zero=(0,)*d
    data=[]
    for t,u in combinations(range(27),2):
        if not dom[t] or not dom[u]:continue
        L=[]
        for a,b in product(dom[t],dom[u]):
            if a==b:
                L.append(([zero]*3,zero))
                continue
            e=a if (a+1)%3==b else b
            s,t1=(t,u) if e==a else (u,t)
            X=mat(C[e],s,t1)
            G=add(*X)
            den=dot(G,ref)
            if den==0:
                assert all(not any(x) for x in X)
                L.append(([zero]*3,zero))
                continue
            assert den>0
            L.append((X,G))
        data.append((t,u,L))
    def width(r):
        return sum(max(abs(dot(x,r)) for c in C for x in [add(c[i*j],neg(c[k*j])) for i,k in combinations(range(3),2)]) for j in (1,3,9))
    return data,missing,list(map(width,rays))

def tri_regions(Q,C,d,tri):
    F=atoms(Q,C)
    cnf=clauses(tri,Q,F,False)
    plane=tuple(sorted(set(t for U in C for t in U if any(t))))
    for signs in product([-1,1],repeat=d):
        rr=[(tuple(s*int(i==j) for j in range(d)),(1<<d)-1-(1<<i)) for i,s in enumerate(signs)]
        for rays in pieces(cnf,rr,plane):
            ref=add(*rays)
            invalid=sum(not any(all(dot(f,ref)>0 for f in A[i]) for A in F) for i in range(27))
            if invalid<=1:yield sorted(rays)
def support(data,ref):
    zero=(0,)*len(ref)
    rows=[]
    for t,u,L in data:
        cs=[[] for _ in range(3)]
        for X,G in L:
            if not any(G):
                for v in cs:v.append(zero)
                continue
            h=dot(G,ref)
            if h<=0:raise ValueError("nonpositive")
            for i,x in enumerate(X):
                v=(D*dot(x,ref)+h//2)//h
                cs[i].append(tuple((2*v-D)*D*b-v*v*a for a,b in zip(G,x)))
        rows.append((t,u,add(*[max(row,key=lambda v:dot(v,ref)) for row in cs])))
    return rows
def gain(rows,h):
    wt=WT[h]
    return tuple(sum(wt[i]*wt[j]*v[k] for i,j,v in rows) for k in range(len(rows[0][2])))
def verify():
    from pathlib import Path
    import json
    if not __debug__:raise SystemExit('Run with assertions enabled')
    source=json.loads(Path(__file__).with_name('planes3.json').read_text())
    nt=nc=nw=0
    for tri,BC in eligible():
        Q,C,d=BC
        assert d>=5
        nt+=1
        for rays in tri_regions(Q,C,d,tri):
            nc+=1
            data,holes,widths=setup(C,Q,rays)
            assert all(x>0 for x in widths)
            cache={}
            cert=source.pop(str((tri,rays)))
            for h in holes or range(28):
                nw+=1
                comb=cert[str(h)]
                assert comb
                weight=0
                L=[0]*d
                for vec,m in comb:
                    assert len(vec)==d and all(type(v)==int for v in vec)
                    assert type(m)==int and m>=0
                    weight+=m
                    if tuple(vec) not in cache:cache[tuple(vec)]=support(data,vec)
                    L=add(L,[m*x for x in gain(cache[tuple(vec)],h)])
                assert weight>0
                assert all(dot(L,r)>(6 if h==27 else 0)*D*D*w*weight for r,w in zip(rays,widths))
    assert not source
    print('PASS. Projection patterns',nt,'cones',nc,'checks',nw)
if __name__=="__main__":verify()

