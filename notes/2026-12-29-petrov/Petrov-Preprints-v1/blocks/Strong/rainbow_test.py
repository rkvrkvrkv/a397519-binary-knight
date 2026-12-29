"""Verify the second family of Rainbow.md and exclude the old color criterion.
This checks the hypotheses; the symbolic proof builds the exchanges in the text.
"""
from collections import Counter

def check(n):
    assert n%12==0 and n>=252
    u=n//4
    profiles=[]
    for owner in range(n):
        block,i=divmod(owner,u)
        profiles.append(Counter({(block,(i+j)%(u+1)):n//3 for j in range(3)}))
    profiles[0][0,0]-=5
    profiles[0][1,0]+=5
    good=cross=0
    for owner,v in enumerate(profiles):
        assert sum(v.values())==n
        cross+=sum(size for (a,c),size in v.items() if a!=owner//u)
        c=[u,0,1][owner//(n//3)]
        chips=[(a,c) for a in range(4)]
        if c==0 and owner<n//3+5:
            chips[1]=(0,c)
        if len(set(a for a,c in chips))==4: good+=1
        v.update(chips)
        assert sum(v.values())==n+4
        assert sum(sorted(v.values())[-2:])<n
    totals=Counter()
    for v in profiles: totals.update(v)
    assert len(totals)==n+4 and set(totals.values())=={n}
    assert cross==5 and good==n-5 and good>=41*cross+35
    # In any admissible grouping, all colors of weight >4 in one row are equal.
    parent={x:x for x in totals}
    def find(x):
        while parent[x]!=x:x=parent[x]
        return x
    for v in profiles:
        colors=[x for x in v if v[x]>4]
        for x in colors:
            parent[find(x)]=find(colors[0])
    assert len(set(find(x) for x in totals))==3
    return n,n+4,good,cross,3

if __name__=='__main__':
    if not __debug__: raise RuntimeError("Run without -O")
    for n in (252,264,276,360,600,1200,2400):
        print('PASS n,k,good,cross,components', *check(n))

