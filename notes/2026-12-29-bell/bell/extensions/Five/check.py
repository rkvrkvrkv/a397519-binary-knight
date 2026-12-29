"""Exact verifier for binary Bell inequalities with five settings against any number of binary settings.

Python 3.10+ and its standard library suffice.  No numerical optimizers are used.
"""
from functools import lru_cache
from itertools import product, combinations_with_replacement
from collections import defaultdict, Counter
import gzip, json, sys

BITS=tuple(product((0,1),repeat=5))
SIGNS=tuple(product((-1,1),repeat=5))
TERN=tuple(x for x in product((-1,0,1),repeat=5) if x<(0,)*5)
FULL=(1<<32)-1
ONES=[sum(1<<j for j,x in enumerate(BITS) if x[i]) for i in range(5)]
UNIT=57600
SMALL=((12,20),(10,15),(10,20),(12,12),(15,15),(20,20),(30,30),(40,40),(60,60))
BIG=((12,20),(10,15),(10,20),(12,15),(12,12),(15,15),(20,20),(24,24),(30,30),(40,40),(60,60),(90,90),(120,120),(240,240))
TANGENTS=(0,1,2,3,4,6,9,12,18)
ORDER=tuple(tuple((i==h)-(i==h+1) for i in range(5)) for h in range(4))

def sub(x,y):
    return tuple(a-b for a,b in zip(x,y))

def dot(x,y):
    return sum(a*b for a,b in zip(x,y))

def charts():
    good=set()
    for w in combinations_with_replacement(range(19),5):
        h=[dot(w,t) for t in BITS]
        if h[1]>=h[30]:
            continue
        groups=defaultdict(int)
        for t in range(32):
            groups[h[t]]|=1<<t
        a=0
        for value in sorted(groups):
            if value>=h[30]:
                break
            a|=groups[value]
            if a.bit_count()>16:
                break
            if value>=h[1]:
                good.add(a)
    return sorted(good)

def witnesses(a):
    d=defaultdict(list)
    for t,x in enumerate(BITS):
        if a>>t&1:
            for v,y in enumerate(BITS):
                if t&~v and not a>>v&1:
                    d[sub(x,y)].append((t,v))
    return dict(d)

def cost(u,z,alpha):
    # Upper bound in scale UNIT=240^2 for the optimized contribution.
    I=[i for i in range(5) if u[i]==1]
    J=[i for i in range(5) if u[i]==-1]
    assert I and J
    s=dot(z,u)
    r=sum(z[i] for i in I+J)
    bound=0
    for sigma in SIGNS:
        if any(c and c!=d for c,d in zip(z,sigma)):
            continue
        p=sum(sigma[i] for i in I)
        q=sum(sigma[i] for i in J)
        pos=p if abs(p)==len(I) else 0
        neg=q if abs(q)==len(J) else 0
        if pos*neg>0:
            continue
        a,b=p+q,p-q
        v=(60*alpha*a//b) if b else 0
        v=max(-60*alpha,min(60*alpha,v))
        value=(UNIT+v*v)*s-480*v*r
        orientation=(-neg if neg else pos)
        if orientation<0:
            value=-value
        if orientation==0:
            value=abs(value)
        bound=max(bound,value)
    return bound

@lru_cache(None)
def phys(u,alpha):
    return tuple(-cost(u,z,alpha) for z in TERN)

@lru_cache(None)
def inequality(u,mode,p,q,d):
    assert isinstance(mode,str)
    if mode=='w':
        assert p==q==d==0
        return tuple(v*UNIT for v in u)
    if mode=='T':
        assert p in RATIOS and q in (0,1,2,3,4) and d==0
        return tuple(64*v*(p+60*(v==1))**2 for v in u)+phys(u,q)
    if mode=='t':
        assert p in TANGENTS and q in (0,1,2,3,4) and d==0
        return tuple(6400*v*(p+6*(v==1))**2 for v in u)+phys(u,q)
    assert mode in ('s','z') and (p,q) in BIG and 0<=d<=5
    radii=tuple(0 if i<d else q if v>0 else p for i,v in enumerate(u))
    weights=tuple(16*v*(60+v*h)**2 for v,h in zip(u,radii))
    c=tuple(v*h*h for v,h in zip(u,radii))
    family=SIGNS[:16] if mode=='s' else TERN
    return weights+tuple(-16*abs(dot(z,c)) for z in family)

def verify_cut(certificate,order,idx,H,B):
    if certificate[0]=="rows":
        return query(certificate,order,H,B,B-3)
    if certificate[0] in ("box","small"):
        return verify_box(certificate,order,idx,H,B)
    if len(certificate)==3:
        family,b,terms=certificate;c=0
    else:
        family,b,c,terms=certificate
        assert family==1 and type(c) is int and c>=0
    assert family in (0,1) and isinstance(b,int) and b>=0 and (family or b==0)
    patterns=TERN if family else SIGNS[:16]
    total=[0]*(5+len(patterns))
    mask=0
    for key,mode,p,q,d,mult in terms:
        assert type(mult) is int and mult>0
        assert type(key) is int and -4<=key<len(order)
        u=order[key] if key>=0 else ORDER[-key-1]
        if mode!='w':
            assert key>=0 and ((mode in ('t','z','T'))==bool(family))
            mask|=1<<idx[u]
        assert all(type(x) is int for x in (p,q,d))
        row=inequality(u,mode,p,q,d)
        for j,coeff in enumerate(row):
            total[j]+=mult*coeff
    a=max(0,max(-v-b*max(3,sum(map(abs,s)))-c*max(2,sum(map(abs,s[1:]))) for v,s in zip(total[5:],patterns)))
    lower=total[4]+sum(min(0,v) for v in total[:4])-H*a-B*b-(B-3)*c
    assert lower>0 and mask, ('invalid certificate',lower)
    return mask


"""Integer verification for joint optimization of the other row responses."""
from itertools import product,combinations
from functools import lru_cache

RATIOS=(0,10,20,30,36,40,45,60,75,90,120,180)
RR=60
HEIGHT=1<<12
SCALE=1<<16

def plane(bounds):
    # X=x, Y=y. The relevant quadrant here is X>0 and Y>0.
    a,b,c,d=bounds
    if b<=0 or d<=0:
        return (0,0)
    x=a+b if a+b>0 else b
    y=c+d if c+d>0 else d
    r=(HEIGHT*x+(x+y)//2)//(x+y)
    return 4*(HEIGHT-r)**2,4*r*r

def cornerbits(J,p):
    return [t for t in product((0,1),repeat=len(J)-1)]

def price_domains(a,b,c,small,fees):
    for degree in (3,4,5):
        for J in combinations(range(5),degree):
            payment=a+b*degree+c*(degree-(0 in J))
            limit=payment*SCALE*HEIGHT**2
            if fees is None:
                # The same price covers the larger support with coordinate 0 included.
                if b==0 and 0 not in J:
                    continue
                if small and degree==3:
                    limit=limit*8//7
                yield J,[SCALE]*5,limit
            elif degree==3:
                for center in J:
                    due=sum(value for value,(x,y) in zip(fees,PAIRS)
                            if center in (x,y) and x in J and y in J)
                    caps=[3*SCALE//4]*5
                    caps[center]=SCALE
                    yield J,caps,limit+due*SCALE*HEIGHT**2
            else:
                yield J,[SCALE]*5,limit

@lru_cache(maxsize=4096)
def prove_prices(items,a,b,c,small=False,fees=None):
    # All D(u,W) are homogeneous and even. Normalize to the boundary of the box.
    edges=[([i for i in range(5) if u[i]==1],[i for i in range(5) if u[i]==-1],m) for u,m in items]
    count=0
    for J,caps,limit in price_domains(a,b,c,small,fees):
        for p in J:
          K=tuple(i for i in J if i!=p)
          bits=cornerbits(J,p)
          queue=[]
          for sign in product((-1,1),repeat=len(K)):
            lo=[0]*5;hi=[0]*5
            hi[p]=lo[p]=caps[p]
            for i,s in zip(K,sign):
                if s<0:lo[i]=-caps[i]
                else:hi[i]=caps[i]
            queue.append((lo,hi))
          while queue:
            lo,hi=queue.pop()
            count+=1
            if count>250000:
                return False,count
            upper=[]
            for I,L,m in edges:
                xmin=sum(lo[i] for i in I)
                xmax=sum(hi[i] for i in I)
                ymin=-sum(hi[i] for i in L)
                ymax=-sum(lo[i] for i in L)
                A,B=plane((xmin,xmax,ymin,ymax))
                C,D=plane((-xmax,-xmin,-ymax,-ymin))
                if A or B or C or D:
                    upper.append((I,L,A*m,B*m,-C*m,-D*m))
            if not upper:
                continue
            for row in bits:
                x=lo.copy()
                for i,s in zip(K,row):
                    if s:x[i]=hi[i]
                val=0
                for I,L,A,B,C,D in upper:
                    X=sum(x[i] for i in I)
                    Y=-sum(x[i] for i in L)
                    val+=max(0,A*X+B*Y,C*X+D*Y)
                if val>limit:
                    break
            else:
                continue
            i=max(K,key=lambda q:hi[q]-lo[q])
            if hi[i]-lo[i]<=1:
                return False,count
            cut=(hi[i]+lo[i])//2
            left=hi.copy();left[i]=cut
            right=lo.copy();right[i]=cut
            queue.extend(((lo,left),(right,hi)))
    return True,count

def verify_box(cert,order,idx,H,B):
    kind,b,c,terms=cert
    assert kind in ('box','small') and type(b) is int and b>=0 and type(c) is int and c>=0
    total=[0]*5
    prices={}
    mask=0
    for key,p,m in terms:
        assert type(m) is int and m>0 and type(key) is int and -4<=key<len(order)
        u=order[key] if key>=0 else ORDER[-key-1]
        if p<0:
            row=[RR**2*v for v in u]
        else:
            assert p in RATIOS and type(p) is int and key>=0
            row=[4*v*(p+RR*(v==1))**2 for v in u]
            mask|=1<<idx[u]
            prices[u]=prices.get(u,0)+m
        for j,v in enumerate(row):total[j]+=v*m
    lower=total[-1]+sum(min(x,0) for x in total[:-1])
    residual=(lower-1)//(RR*RR)-b*B-c*(B-3)
    a=residual//H
    assert a>=0 and mask
    assert (a*H+b*B+c*(B-3))*RR**2<lower
    assert kind=="box" or (B<=16 and H==4)
    ok,n=prove_prices(tuple(sorted(prices.items())),a,b,c,kind=="small")
    assert ok,('price bound failed',n)
    return mask

def query(cert,order,H,B,C,d=5,scope=()):
    kind,charges,terms=cert
    assert kind=='rows' and len(charges)==12+len(scope)
    assert all(type(u) is int and 0<=u<10**11 for u in charges)
    b,c,*prices=charges
    pay=b*B+c*C+sum(prices[:10])
    p=prices[:10]
    for m,J in zip(prices[10:],scope):
        pay+=(len(J)-1)*m
        for i in J:p[i]+=m
    totals=[0]*5
    energy={}
    mask=0
    for i,r,m in terms:
        assert type(r) is int
        assert type(i) is int and -4<=i<len(order) and type(m) is int and 0<m<10**11
        u=order[i] if i>=0 else ORDER[-i-1]
        if r<0:row=[3600*q for q in u]
        else:
            assert r in RATIOS and i>=0
            row=[4*q*(r+60*(q==1))**2 for q in u]
            mask|=1<<i
            energy[u]=energy.get(u,0)+m
        for j,q in enumerate(row):totals[j]+=m*int(q)
    lower=totals[4]+sum(min(t,0) for t in totals[5-d:4])
    a=((lower-1)//3600-pay)//H
    assert (a*H+pay)*3600<lower
    assert a>=0
    assert mask
    ok,n=prove_prices(tuple(sorted(energy.items())),a,b,c,False,tuple(p))
    assert ok,('pair price failed',n)
    return mask

def cover(A,Ubound,d,F,strict=True,collect=None):

    W=tuple(d.values())
    N=len(W)
    def indices(x):
        while x:
            m=x&(-x)
            yield m.bit_length()-1
            x-=m
    F=sorted(set(F),key=lambda c:(c.bit_count(),-sum(len(W[i]) for i in indices(c)),c))
    ruled_by=[0]*N
    labels=[]
    for c in F:
        t=tuple(indices(c))
        for i in t:
            ruled_by[i]|=1<<len(labels)
        labels.append(t)
    all_cuts=(1<<len(labels))-1
    all_dirs=(1<<N)-1
    width=max(map(len,W))
    base=[0]*width
    erase=[[0]*width for _ in range(32)]
    for i,edges in enumerate(W):
        assert len(set(v for e in edges for v in e))==2*len(edges)
        for k,(x,y) in enumerate(edges):
            base[k]|=1<<i
            erase[x][k]|=1<<i
            erase[y][k]|=1<<i

    selected={}
    seen=set()
    def descend(U,slots,require_all):
        if U in seen or U.bit_count()>Ubound:
            return
        seen.add(U)
        a=A&~U
        b=(FULL^A)&~U
        if not (a&ONES[-1] and b&~ONES[-1]):
            return
        if require_all and not all((a&m and b&~m) for m in ONES):
            return
        have=0
        for direction_set in slots:
            have|=direction_set
        if have not in selected:
            ok=all_cuts
            for i in indices(have^all_dirs):
                ok&=~ruled_by[i]
            if not ok and collect is not None:
                collect.add(U)
                return
            assert ok,('uncovered chart and missing subset',A,U)
            selected[have]=labels[(ok&-ok).bit_length()-1]
        left=Ubound-U.bit_count()
        if left==0:
            return
        for i in selected[have]:
            options=[(x,y) for x,y in W[i] if not U&((1<<x)|(1<<y))]
            assert options
            if len(options)>left:
                continue
            for group in product(*options):
                V=U|sum(1<<x for x in group)
                if V in seen:
                    continue
                new=slots
                for x in group:
                    new=[cur&~rem for cur,rem in zip(new,erase[x])]
                descend(V,new,require_all)
    descend(0,base,strict)
    return len(seen)
def exact(k,frontier,A):
    out=set()
    for U in frontier:
      for extra in combinations((i for i in range(32) if not U>>i&1),k-U.bit_count()):
        M=U|sum(1<<x for x in extra)
        if all(A&~M&m and (FULL^A)&~M&~m for m in ONES):out.add(M)
    return sorted(out)
def ideals():
    def below(t,v):
        return all(sum(t[j:])<=sum(v[j:]) for j in range(5))
    down=[sum(1<<j for j,t in enumerate(BITS) if below(t,v)) for v in BITS]
    up=[sum(1<<j for j,v in enumerate(BITS) if below(t,v)) for t in BITS]
    out=[]
    def visit(lo,hi):
        if lo&hi or lo.bit_count()>16:return
        left=FULL^(lo|hi)
        if not left:
            out.append(lo)
            return
        i=(left&-left).bit_length()-1
        visit(lo|down[i],hi)
        visit(lo,hi|up[i])
    visit(down[1],up[30])
    return sorted(out)

"""Refine a branch by the exact tie projection and a rank check."""
from itertools import combinations
from functools import lru_cache
from math import gcd

PAIRS=tuple(combinations(range(5),2))

@lru_cache(maxsize=2048)
def dominates(u,v):
    return all(sum(BITS[u][i:])>=sum(BITS[v][i:]) for i in range(5))

def append(basis,col):
    for k,row in basis:
        if col[k]:
            a,b=col[k],row[k]
            col=tuple(b*x-a*y for x,y in zip(col,row))
            g=gcd(*col)
            if g>1:col=tuple(x//g for x in col)
    k=next((i for i,x in enumerate(col) if x),None)
    return basis+[(k,col)] if k is not None else None

def independent(columns):
    B=[]
    for col in columns:
        B=append(B,col)
        if B is None:return None
    return B

def circuit(basis,W,J):
    for i in J:
        basis=append(basis,W[i])
        if basis is None:return True
    return False

def affine(Q):
    return [(1,)*len(Q)]+[tuple(BITS[t][i] for t in Q) for i in range(5)]

def branches(A,M,d,n,k):
    T=[t for t in range(32) if t not in M]
    L=[t for t in T if A>>t&1]
    R=[t for t in T if not A>>t&1]
    mask=(1<<d)-1
    C=set()
    C.update(t&mask for t in L if not any(dominates(q&mask,t&mask) and (q&mask)!=(t&mask) for q in L))
    C.update(t&mask for t in R if not any(dominates(t&mask,q&mask) and (q&mask)!=(t&mask) for q in R))
    S=affine(T)
    W=[tuple(BITS[t][i]*BITS[t][j] for t in T) for i,j in PAIRS]
    for z in [None]+sorted(C):
        tie=[t for t in T if t&mask==z]
        g=6-len(tie)
        if g+3*(n-1)>27-k:continue
        if n==6 and k==6 and g!=d:continue
        if n==7 and k==3 and g!=d:continue
        # A split across values of an inactive coordinate is a true tie.
        if d==4 and any(((A>>t)^(A>>(t^16)))&1 and t&mask!=z for t in T):
            continue
        a=sorted(set(L+tie))
        b=sorted(set(R+tie))
        if any((t&mask)==(v&mask) and (t&mask)!=z for t in a for v in b):continue
        if min(len(a),len(b))<6:continue
        if independent(affine(a)) is None or independent(affine(b)) is None:continue
        if tie:
           forms=[tuple(BITS[t][i]-BITS[tie[0]][i] for t in T) for i in range(len(tie)-1,5)]
        else:
           forms=S
        projected=[tuple(u if A>>t&1 else 0 for t,u in zip(T,f)) for f in forms]
        base=independent(S+projected)
        if base is None:continue
        # At least this many degree-three helpers are forced by the dimension budget.
        # Each needs two further independent pair coordinates.
        lower=4*n-27+k+(d==5)+(g-d)
        pairspan=base
        for col in W:
            pairspan=append(pairspan,col) or pairspan
        if len(pairspan)-len(base)<2*lower:
            continue
        U=sorted({sub(BITS[t],BITS[v]) for t in a for v in b if t&~v})
        # At most three other rows see the largest bit in this case.
        if n==6 and k==6:
            incident=base
            for pair,col in zip(PAIRS,W):
                if 4 in pair:incident=append(incident,col) or incident
            if len(incident)-len(base)<=1 and (0,-1,-1,-1,1) in U and all(
                tuple((j==h)-(j==4) for j in range(5)) in U for h in (1,2,3)):
                continue
        low=[t for t in range(32) if A>>t&1 or t&mask==z]
        high=[t for t in range(32) if not A>>t&1 or t&mask==z]
        order=sorted({sub(BITS[t],BITS[v]) for t in low for v in high if t&~v})
        yield z,g,order,U,base,W
def branch_key(n,k,A,M,d,z):
    return f"{n}_{k}_{A}_{M}_{d}_{z}"

SPECIAL=(353703191,353834263,353834775,387389207)
J=(1,2,4)
def analytic(n,k,A,M):
    if n!=7 or A not in SPECIAL:return False
    if k==0:return True
    mask=sum(1<<j for j in M)
    return all(any(not mask&((1<<(e+b))|(1<<(7-e+b))) and (A>>(e+b)&1) and not (A>>(7-e+b)&1) for b in (0,8,16,24)) for e in J)

def check_extra(n,k,A,miss,extra,used):
    M=[t for t in range(32) if miss>>t&1]
    if analytic(n,k,A,M):
        return 0
    total=0
    for d in (4,5):
        for z,g,order,U,base,W in branches(A,M,d,n,k):
            key=branch_key(n,k,A,miss,d,z)
            assert key not in used
            used.add(key)
            scopes,cert=extra[key]
            for J in scopes:
                assert J and sorted(set(J))==J and all(type(i) is int and 0<=i<10 for i in J)
                assert circuit(base,W,J)
            B=27-k-g
            C=B-3+(d==5)
            mask=query(cert,order,n-1,B,C,d,scopes)
            have=sum(1<<j for j,u in enumerate(order) if u in U)
            assert not mask&~have
            total+=1
    return total

def check(n,k,cases):
    from pathlib import Path
    path=Path(__file__).with_name(f'n{n}k{k}.json.gz')
    with gzip.open(path,'rt') as f:
        data=json.load(f)
    H=n-1
    B=20 if n==5 and k==4 else 23-k
    assert (data['bound'],data['H'],data['B'])==(k,H,B)
    assert sorted(map(int,data['cases']))==cases
    extra=data.get('extra',{})
    used=set()
    total=Counter()
    for A in cases:
        d=witnesses(A)
        order=tuple(d)
        idx={u:i for i,u in enumerate(order)}
        certs=data['cases'][str(A)]
        if n==5:assert all(c[0]!="rows" for c in certs)
        F=[verify_cut(cert,order,idx,H,B) for cert in certs]
        frontier=set()
        nodes=cover(A,k,d,F,collect=frontier)
        if n==5:assert not frontier
        survivors=exact(k,frontier,A)
        final=sum(check_extra(n,k,A,miss,extra,used) for miss in survivors)
        total.update(charts=1,nodes=nodes,certificates=len(F),exact_cases=len(survivors),extra=final)
        print(n,k,A,len(F),nodes,len(survivors),final,flush=True)
    assert used==set(extra)
    print('verified',path.name,'bound',k,'H',H,'B',B,dict(total),flush=True)

if __name__=='__main__':
    if not __debug__:
        raise RuntimeError('Assertions must be enabled.')
    cases=charts()
    assert len(cases)==36 and cases==ideals()
    print('36 charts, identical by both generation methods')
    selected=sys.argv[1:]
    valid={f'{n}{k}' for n in (5,6,7) for k in ({5:range(4,8),6:range(7),7:range(4)}[n])}
    assert set(selected)<=valid
    for n,last in ((5,7),(6,6),(7,3)):
        for k in range(4 if n==5 else 0,last+1):
            if selected and f'{n}{k}' not in selected:continue
            check(n,k,cases)
    print('Selected checks passed.' if selected else 'All checks passed.')
