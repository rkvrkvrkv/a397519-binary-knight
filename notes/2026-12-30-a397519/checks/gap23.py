"""Direct tests for Theorem 23, without trusting the scalar gap formula."""
from itertools import combinations
from math import comb

def shift(x, d):
    return {i+j for i in x for j in (-d,d)}

def valid(p):
    return all(x in shift(p,2) for x in p)

def gaps(p):
    s = sorted(p)
    return [(x,y) for x,y in zip(s,s[1:]) if y-x>2]

def subsets(z):
    z = sorted(z)
    for n in range(len(z)+1):
        for a in combinations(z,n):
            yield set(a)

def edits(p, pool):
    for a in subsets(pool):
        if any(0<abs(x-y)<9 for x in a for y in a):continue
        if any(y-x>=8 and x+3 in a and y-3 in a for x,y in gaps(p)):continue
        yield a

def grow(p,a):
    # Derive a G subset from the exact parent and the distance-two
    # constraint on the predecessor. No assumption about its other bits.
    x = p | a
    forced = {z for z in range(min(p)-1,max(p)+2,2)
              if not shift({z},2) & x and shift({z},1) <= shift(x,2)}
    q = shift(p,1)-shift(a,2)
    assert q <= forced and valid(q)
    return q

def cand(p):
    return set(range(min(p),max(p)+1,2))-shift(p,2)

def test():
    count = base = forced = subs = reps = 0
    for m in range(2,15):
        for j in range(1<<(m-2)):
            p = {0,2*m-2}|{2+2*i for i in range(m-2) if j>>i&1}
            if not valid(p):continue
            g = gaps(p)
            D = max([8]+[y-x for x,y in g])
            w = set(range(-3,2*m+2,2))-shift(p,1)
            for a in edits(p,w):
                count += 1
                q = grow(p,a)
                v = cand(p)
                assert not shift(q,1)&v
                u = gaps(q)
                assert [y-x for x,y in u]==[d-2+2*((x+3 in a)+(y-3 in a))
                    for x,y in g if (d:=y-x)>=6]
                if D==8:
                    assert len(cand(q)) <= len(a)
                    base += 1
                    continue
                forbid = {i for x,y in u if y-x==D for i in (x+3,y-3)}
                assert len(forbid)<=2*len(a)
                for b in edits(q,v-forbid):
                    r = grow(q,b)
                    assert max([0]+[y-x for x,y in gaps(r)])<=D-2
                    subs+=1
                for b in edits(q,v):
                    r = grow(q,b)
                    if any(y-x>D-2 for x,y in gaps(r)):
                        assert forbid & b
                        forced+=1
            for z in range(1,2*m-2,2):
                q = p-shift({z},1)
                q &= shift(q,2)
                if z>=6 and z<=2*m-8:
                    assert min(q)==0 and max(q)==2*m-2
                    assert max([0]+[y-x for x,y in gaps(q)])<=2*D+8
                    reps+=1
    assert min(count,base,forced,subs,reps)>0
    print('one-step',count,'base case',base,'two-step',subs)
    print('two-step failures avoided by forbidding',forced,'initial repairs',reps)
    # Check the numerical estimates using integer comparisons.
    assert 5**4 > 2*4**4
    for n in (6,18):
        # First and second terms of (1+1/2^n)^(2^(n+1)).
        assert 1+(2**(n+1))//(2**n)>2
        for d in range(1,40):
            assert sum(comb(d,j)*2**(n*(d-j)) for j in range(d+1))==(2**n+1)**d
    assert 18*2**19*9 < 2**28
    assert 18*128*(1+144*(1+2)) < 2**22
    for g in range(8,1001,2):
        L = 2**(28+22*(3*g-4))
        assert 40+20*g*L*200 < 2**(100*g)
    print('real-log constants via binomial and integer bounds PASS')
    print('Gap23 PASS')
if __name__=='__main__':test()
