"""Rigorous endpoint comparison for the BSC regular-constituent envelopes.
Python >= 3.10, standard library only. Integer arithmetic proves inequalities.
Decimals in human-readable tables are for orientation only.
"""
from collections import Counter
from itertools import product, permutations
from functools import lru_cache
from decimal import Decimal as Dec, getcontext
getcontext().prec=35
S=1<<80
GAMMA=1000 # grid denominator
END=125
def groups():
    # Direct products of cyclic groups, dihedral groups, quaternion group.
    ab=[(i,) for i in range(1,13)]+[(2,2),(2,4),(2,2,2),(3,3),(2,6)]
    for dims in ab:
        el=list(product(*(range(d) for d in dims)))
        yield 'x'.join('C'+str(d) for d in dims),[
            tuple(el.index(tuple((x+y)%d for x,y,d in zip(a,b,dims))) for b in el) for a in el]
    for k in (3,4,5,6):
        for twist in ((0,k//2) if k in (4,6) else (0,)):
            # Elements r^i s^j, s r s^{-1}=r^{-1}, s^2=r^twist.
            el=list(product(range(k),range(2)))
            yield (('Q8' if k==4 else 'Dic3') if twist else 'D'+str(k*2)),[
                tuple(el.index(((i+(-1)**j*u+twist*j*v)%k,(j+v)%2)) for u,v in el)
                for i,j in el]
    el=[v for v in permutations(range(4)) if sum(v[i]>v[j] for i in range(4) for j in range(i+1,4))%2==0]
    yield 'A4',[tuple(el.index(tuple(a[i] for i in b)) for b in el) for a in el]
def validate(g):
    d=len(g)
    assert len(set(g))==d and tuple(range(d)) in g
    assert all(sorted(a)==list(range(d)) for a in g)
    assert all(len(set(a[i] for a in g))==d for i in range(d))
    assert all(tuple(a[i] for i in b) in g for a in g for b in g)
    def order(a):
        u=tuple(range(d))
        for j in range(1,d+1):
            u=tuple(a[i] for i in u)
            if u==tuple(range(d)):return j
    return tuple(sorted(map(order,g)))

def spectra(g):
    # For each binary seed orbit keep one histogram of distance polynomials.
    d=len(g)
    remaining=set(range(1<<d))
    spec=Counter()
    while remaining:
        x=min(remaining)
        xs=[sum(((x>>i)&1)<<a[i] for i in range(d)) for a in g]
        orb=set(xs)
        assert not (orb-remaining)
        remaining.difference_update(orb)
        h=Counter()
        for y in range(1<<d):
            v=[0]*(d+1)
            for w in xs: v[(w^y).bit_count()]+=1
            h[tuple(v)]+=1
        spec[tuple(sorted(h.items()))]+=len(orb)
    assert sum(spec.values())==1<<d
    return spec

def logmant(lo,den):
    # ln(lo/den) = 2 atanh(z), z=(lo-den)/(lo+den) in [0,1/3].
    # Each multiply and divide is rounded downward. Error in a stored power
    # is < 4 fixed-point units by induction. The tail after 32 terms is < 1 unit.
    assert den<=lo<=den*2
    z=((lo-den)*S)//(lo+den)
    q=z*z//S
    a=z
    total=0
    for k in range(1,64,2):
        total+=a//k
        a=a*q//S
    return total*2,total*2+512
LN2=logmant(2,1)
@lru_cache(maxsize=40000)
def neglog(n,d):
    assert 0<n<=d
    i=d.bit_length()-n.bit_length()
    if (n<<i)<d:i+=1
    a,b=logmant(n<<i,d)
    return i*S-(b*S+LN2[0]-1)//LN2[0],i*S-a*S//LN2[1]
def entropy(ns,d):
    lo=hi=0
    for n in ns:
        if n:
            l,r=neglog(n,d)
            lo+=l*n; hi+=r*n
    return lo//d,(hi+d-1)//d
def scores(data,a):
    e=GAMMA
    hlo,hhi=entropy([a,e-a],e)
    out={}
    for name,(d,spec) in data.items():
        w=[a**i*(e-a)**(d-i) for i in range(d+1)]
        den=d*e**d
        @lru_cache(None)
        def term(v):
            n=sum(i*j for i,j in zip(w,v))
            if n==0:return 0,0
            l,r=neglog(n,den)
            return l*n,r*n
        best=[-S,-S]
        avg=[0,0]
        for poly,mass in spec.items():
            low=high=0
            for v,num in poly:
                lo,hi=term(v)
                low+=lo*num; high+=hi*num
            l=low//(den*d)-hhi
            r=(high+den*d-1)//(den*d)-hlo
            best=[max(best[0],l),max(best[1],r)]
            avg[0]+=mass*l
            avg[1]+=mass*r
        out[name]=(tuple(best),(avg[0]//(1<<d),(avg[1]+(1<<d)-1)//(1<<d)))
    return out, (S-hhi,S-hlo)
def show(v):
    return f"{Dec(v)/S:.15f}"
def run():
    assert 2*S*9 < 8*3**65 # safe tail bound in logmant
    data={}; seen=set()
    for name,g in groups():
        key=validate(g)
        assert key not in seen
        seen.add(key)
        data[name]=(len(g),spectra(g))
    assert [sum(d==i for d,h in data.values()) for i in range(1,13)]==[1,1,1,2,1,2,1,5,2,2,1,5]
    print('Group types',len(data))
    print('Seed and group pairs',sum(1<<d for d,_ in data.values()))
    print('Distinct spectra',sum(len(h) for d,h in data.values()))
    tail=(neglog(1,13)[1]+12)//13
    print('Tail upper bound log2(13)/13', show(tail))
    prev,_=scores(data,0)
    margins=[S,S]
    for k in range(1,END+1):
        curr,C=scores(data,k)
        for t,winner in enumerate(('C3','C5')):
            best=curr[winner][t][0]
            other=max([tail]+[v[t][1] for n,v in prev.items() if n!=winner])
            assert best>other, (k,t,winner,show(best),show(other))
            margins[t]=min(margins[t],best-other)
        if k==100: snapshot=(curr,C)
        prev=curr
    assert margins[0]*1000000>88*S and margins[1]*1000000>727*S
    print('Grid cells',END, 'denominator',GAMMA)
    print('Minimum comparison margins (rounded)', *map(show,margins))
    prev,C=snapshot
    print('p = 1/10')
    print('Group          max per bit          uniform mean per bit')
    for n,v in sorted(prev.items(),key=lambda z:(data[z[0]][0],z[0])):
        assert all(r-l<S//10**18 for l,r in v)
        print(f'{n:10s}',show(v[0][0]),show(v[1][0]))
    def report(name,L,H):
        # Output outward-rounded endpoints to 14 decimal places.
        low=(L*10**14)//S
        high=(H*10**14+S-1)//S
        print(name,'in',f'[{Dec(low)/10**14:.14f}, {Dec(high)/10**14:.14f}]')
    report('C',*C)
    report('A',*prev['C3'][0])
    report('B',*prev['C5'][1])
    report('C-B',C[0]-prev['C5'][1][1],C[1]-prev['C5'][1][0])
    report('C-A',C[0]-prev['C3'][0][1],C[1]-prev['C3'][0][0])
    report('A-B',prev['C3'][0][0]-prev['C5'][1][1],prev['C3'][0][1]-prev['C5'][1][0])
    print("All strict comparisons verified")
if __name__=="__main__":
    if not __debug__:raise SystemExit("Run without -O")
    run()
