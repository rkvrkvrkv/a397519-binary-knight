"""Independent finite tests for separated lists in the mixed comparison.
No assumptions about recurrence, and no finite simulation of large-N growth.
"""
from itertools import product, combinations
from random import Random

def separated(a):
    s=sorted(a)
    return all(y-x>=7 or (y-x)%2==0 for x,y in zip(s,s[1:]))
def advance(a,d):
    return {x+d for x in a} | {x-d for x in a if x-7*d not in a}
def dist(a,x):
    return min(abs(t-x) for t in a)
trials=checks=0
for mask in range(1,1<<17):
    a={i for i in range(17) if mask>>i & 1}
    if not separated(a):continue
    for d in (-1,1):
        b=advance(a,d)
        assert separated(b) and all(x+d in b for x in a)
        for t in range(-13,30):
            r=max(8,dist(a,t))
            assert dist(b,t)<=r-1
            checks+=1
        trials+=1
print('oriented lists',trials,'pointwise radius tests',checks)
rng=Random(519)
n=0
for p,g,h in product((0,1),range(1,20),range(1,9)):
    R=2*g*h
    for _ in range(40):
        proper=[p]
        while proper[-1]<90*R:
            proper.append(proper[-1]+2*rng.randint(1,g))
        xs=[(5+10*i)*R+2*rng.randrange(R)+1-p for i in range(8)]
        res=[]
        for x in xs:
            y=min(proper,key=lambda y:abs(y-(x-R-g)))
            assert x-2*R<=y<=x-R
            res.extend((y,x))
        assert all(t%2==(p+i)%2 for i,t in enumerate(res))
        assert all(t-s>=R for s,t in zip(res,res[1:]))
        n+=1
print('extracted alternating lists',n)
# Decode cuts from the word, without using the labelled runs.
# Use small windows *and* actual lower-regime constants, sampling subsets.
tests=0
for t,p,B in product((1,2,3,7,17,41),(0,1),(180,600,49824)):
    mid=[(i+2)*B+rng.randrange(-B//8,B//8) for i in range(t)]
    k=(t+3)*B
    for rep in range(40):
        cuts=[]
        for m in mid:
            opts=range((m-B//10+1)//2*2,m+B//10+1,2)
            assert len(opts)>=B/12
            cuts.append(rng.choice(opts))
        runs=[]
        last=-5
        for i,c in enumerate(cuts+[k+3]):
            z=last+5
            z+=((p+i)-z)%2
            r=range(z,c-6+1,2)
            assert r and r[-1]+2<k
            runs.append(r)
            last=c
        assert sum(len(a) for a in runs)>=k//2-10*(t+1)
        assert all(s[0]-r[-1]>=11 for r,s in zip(runs,runs[1:]))
        words=set()
        for i,r in enumerate(runs):
            if i:words.add(r[0])
            words.update(rng.choice(r) for _ in range(10))
        decoded=[]
        for i,m in enumerate(mid):
            x=min(y for y in words if abs(y-m)<=B//6 and y%2==(p+i+1)%2)
            decoded.append(x-5-(x-5)%2)
        assert decoded==cuts
        tests+=1
print('word decodings',tests)
# With B/12 >= 4096 the crude lower estimate exceeds even j for j>=32.
for j in range(32,100001):
    w=(j**4-1).bit_length()-1
    assert 2**(w-10)>j
print('integer comparisons',100001-32)
print('landmarks PASS')
