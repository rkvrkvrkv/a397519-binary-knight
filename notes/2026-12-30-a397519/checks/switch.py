"""Independent checks for bounded-gap counters and charging by actual words.
All masks in the word tests are synthetic. Counts of switches are recomputed
from the bits, without using the chosen runs or their decoder.
"""
from fractions import Fraction
from itertools import product
from random import Random
r=Random(51919)

# All words with three disjoint windows. For a fixed label use an upper
# bound t_s which can exceed the number of changes in the actual word.
n=17
slots=[(0,4),(6,10),(12,16)]
freq=[0]*3
weights=[0]*4
changes=used=overlap=0
for mask in range(1<<n):
    zeros=[i for i in range(n) if mask>>i&1]
    trans=[(x,y) for x,y in zip(zeros,zeros[1:]) if (x+y)%2==1]
    d=len(trans)
    tags=[]
    for s,(a,b) in enumerate(slots):
        t=(2,4,8)[s]
        if d<=t and any(a<=x<y<=b for x,y in trans):
            freq[s]+=1
            tags.append(t)
    assert len(tags)<=d and sum(Fraction(1,x) for x in tags)<=1
    used+=bool(tags)
    overlap+=len(tags)>1
    weights[len(tags)]+=1
    changes+=d
weighted=sum(Fraction(k,t) for k,t in zip(freq,(2,4,8)))
assert weighted<=used and overlap
print('words',1<<n,'transitions',changes,'labels',freq,'frequencies',weights)
print('weighted',str(weighted),'union',used,'multiply charged',overlap)

# The prescribed charged switch has a first and a last zero inside its
# own slot. Other switches use independently placed even cuts.
# Test exact word construction on a smaller geometric model as well as
# sampling at the actual numerical threshold in (64).
trials=0
for B in (120,480,50000):
    for t,p in product((1,2,3,6,12,21),(0,1)):
        j=(t+3)*5*B
        for _ in range(20):
            s=r.randrange(t)
            marked=(s+1)*5*B
            mids=[5*(i+1)*B+2*B for i in range(t)]
            cuts=[m if i==s else m+2*r.randint(-B//20,B//20) for i,m in enumerate(mids)]
            avail=[]
            lo=0
            for i,c in enumerate(cuts+[j+3]):
                start=lo+((p+i-lo)%2)
                run=range(start,c-6+1,2)
                assert len(run)>1 and run[-1]+2<j
                avail.append(run)
                lo=c+5
            zset={q[0] for q in avail[1:]}|{avail[s][-1]}
            for q in avail:
                zset.update(r.choice(q) for i in range(15))
            zs=sorted(zset)
            assert sum(map(len,avail))>=j//2-10*(t+1)
            sw=[(x,y) for x,y in zip(zs,zs[1:]) if (x-y)%2]
            assert len(sw)<=t
            a,b=marked-B,marked+6*B
            assert any(a<=x<y<=b for x,y in sw)
            for i,m in enumerate(mids):
                first=min(x for x in zs if abs(x-m)<=B//6 and (x-p-i)%2)
                assert (first-5)//2*2==cuts[i]
            trials+=1
print('charged constructions',trials)

# A random wrong point must have distance >=15 from the endpoint guards
# and every gauge centre. Drop incompatible starts. Check both choices
# of the new orientation. The test removes a whole neighbourhood, even
# where mere compatibility would allow one more pair.
tests=0
for p in (0,1):
    for g0 in (80,100,144,256):
        for _ in range(800):
            j=8*g0
            centers=[0,j]+[r.randint(16,j-16) for _ in range(6)]
            a=r.randrange(40+1-p,j-40,2)
            if min(abs(a-x) for x in centers)<15:continue
            guards={x for s in centers for x in range(max(s-12,0),s+11) if x%2==p}
            starts={p}
            x=p
            while x+g0//4<j:
                x+=2*r.randint(1,g0//8)
                starts.add(x)
            starts.update(guards)
            out=sorted({x for x in starts if abs(x-a)>4}|guards)
            assert all(min(abs(x-a),abs(x+2-a))>=3 for x in out)
            assert max(y-x for x,y in zip(out,out[1:]))<=g0
            tests+=1
print('compatible nets',tests)

# Simultaneous spreading from interior starts. At a single step a point
# only affects targets near it. Count the visited target neighbourhoods.
spreads=targets=0
for g1 in (3,6,12):
    steps=4*g1+100
    for _ in range(24):
        j=120000
        sites=[r.randint(100,j-100) for _ in range(12)]
        A=[{(x+r.randint(-g1,g1))//2*2} for x in sites]
        exc=set()
        for u in range(steps):
            for attempt in range(1000):
                a=r.randrange(100+(1-u)%2,j-100,2)
                if all(all(abs(y-a)>=3 and abs(y+2-a)>=3 for y in R) for R in A):break
            else:raise AssertionError
            for i,(R,x) in enumerate(zip(A,sites)):
                if abs(a-x)<=2*steps+50:
                    exc.add(i)
                A[i]={y+d for y in R for d in (-1,1) if y+d>=0 and a!=y+1+4*d}
                assert A[i]
        for i,x in enumerate(sites):
            if i not in exc:
                pairs=A[i]
                assert all(y in pairs or y-2 in pairs for y in range(x-12,x+13) if y%2==0)
                targets+=1
        spreads+=1
assert targets>350
print('spreads',spreads,'unspoiled centres',targets)
for t in range(1,1001):
    assert 2**(t-1)>=t
    assert (4096**(t-1))*2**22>=t*2**(11+11*t)
print('switch PASS')

