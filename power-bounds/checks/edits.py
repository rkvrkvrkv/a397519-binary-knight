"""Local moves in Sections 1 and 8-11. The tests illustrate the general argument."""
from itertools import combinations

def near(s,d):
    return {i+j for i in s for j in (-d,d) if i+j>=0}

def sites(starts):
    return starts | {i+2 for i in starts}

def move(a,b):
    s,t = sites(a), sites(b)
    assert near(t,1)<=near(s,2)
    assert not near(t,2)&s

for i in range(100):
    move({i},{i+1}|({i-1} if i else set()))
count=0
for a in range(60):
    for b in range(a+7,80,2):
        x,y=a,b
        while (x,y)!=(0,7):
            xx,yy=(x-1 if y-x==7 or x>1 or (x==1 and y-x>=7) else 1),y-1
            assert xx>=0 and yy-xx>=7
            move({x,y},{xx,yy})
            move({xx,yy},{x,y})
            x,y=xx,yy
            count+=1
for i in range(1,60):
    move({i,i+5},{i-1,i+6})
print('Two-marker transport steps checked in both directions:',count)
def subsets(l):
    for n in range(len(l)+1):
        for v in combinations(l,n):
            yield set(v)
def radius(k,s):
    return max(min(abs(x-t) for t in s) for x in range(k))
tests=0
for k in range(2,14):
    for p in (0,1):
        for s in subsets(list(range(p,k,2))):
            if not s: continue
            r=radius(k,s)
            if r==1:
                assert s==set(range(p,k,2))
                continue
            children=near(s,1)&set(range(k))
            move(s,children)
            assert radius(k,children)<=r-1
            for i in range(k):
                for j in range(i,min(i+r+1,k)):
                    interior={a for a in s if i<=a<=j}
                    if interior: chosen={min(interior)}
                    else:
                        chosen={t for t in [max((a for a in s if a<i),default=None),
                                            min((a for a in s if a>j),default=None)] if t is not None}
                        chosen={t for t in chosen if i-r<=t<=j+r}
                    assert 1<=len(chosen)<=2
                    assert all(min(abs(x-t) for t in chosen)<=r for x in range(i,j+1))
                    tests+=1
print('Intervals and two-root choices checked:',tests)
