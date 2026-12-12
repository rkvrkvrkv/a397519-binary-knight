# Check Section 14. W,U are the previous two actual masks through 10.
# Launch and later steps satisfy the same assignment hypotheses on [0,6].
# H is the implied set of assigned sites known to be free at the previous turn.
def atk(x,d):
    return (x<<d)|(x>>d)
def ordinary(f):
    return not(f&(f>>1)&127 or f&330==330 or f&660==660)
def sites(p,b):
    return sum(1<<j for j in range(p,b+1,2))
n=0
for p in (0,1):
    for w in range(2048):
        if w&sites(1-p,6):continue
        for u in range(2048):
            if u&sites(p,6) or u&atk(w,2):continue
            if not ordinary(u|sites(1-p,4)):continue
            f=511&~(atk(w,1)|atk(u,2))
            if not ordinary(f):continue
            assert f&31==sites(p,4)
            assert not f&sites(1-p,6)
            n+=1
assert n==8969
print("ordinary continuation cases",n)
# With 24 free, the row one turn earlier lacks 0,2,4,6.
for w in range(128):
    for u in range(128):
        f=31&~(atk(w,1)|atk(u,2))
        if f&20==20:
            assert not u&85 and f&1
print("reset checks passed")
