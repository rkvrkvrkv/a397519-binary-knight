"""Finite graph and low counter checks for Appendix A. Python 3, no dependencies."""
from collections import defaultdict

def mask(s):
    return sum(1 << int(i) for i in s)
def attack(a, d):
    return (a << d) | (a >> d)
def has(a,b):
    return (a & b) == b

pairs = [mask(s) for s in "01 03 12 14".split()]
def clean(a):
    return not any(has(a,p) for p in pairs)
masks = [a for a in range(256) if clean(a)]
graph = defaultdict(list)
for a in masks:
    for b in masks:
        if b & attack(a,2):
            continue
        clash = attack(a,1) | attack(b,2)
        forced = 63 & ~clash
        for c in masks:
            if not (c & clash) and clean(c|forced) and not has(c|forced,mask("02")):
                graph[a,b].append((b,c))

def cyclic(u):
    # A vertex on a directed cycle can reach itself by a nonempty walk.
    pending = list(graph[u])
    seen = set()
    while pending:
        v = pending.pop()
        if v == u:
            return True
        if v not in seen:
            seen.add(v)
            pending.extend(graph.get(v,()))
    return False

cycles = {u for u in graph if cyclic(u)}
assert len(masks) == 112 and len(graph) == 804
assert sum(map(len,graph.values())) == 6576
assert len(cycles) == 43
cyclic_masks = {b for a,b in cycles}
assert cyclic_masks == {mask(x) for x in "04 047 05 15 16 2 25 26 27 256 257 267 2567".split()}
run = {mask("04"),mask("047")}
assert all(c in run for u in cycles if u[1] in run
           for b,c in graph[u] if (b,c) in cycles)
print("112 masks, 804 active states, 6576 directed edges.")
print("43 cycle states, with row masks",sorted(cyclic_masks))

# At a shortened actual row x, the predecessor u and successor v avoid
# attacks, so their two free sets must satisfy the following implications.
for S,split,T,R in [("057",0,"14","03"),("168",1,"057","14"),("079",0,"168","03")]:
    x = mask(S)
    for u in range(1<<11):
        if attack(x,2) & u or (u >> split & 1):
            continue
        assert not mask(T) & (attack(x,2) | attack(u,1))
    for v in range(1<<11):
        if attack(x,2) & v or attack(1<<split,1) & v:
            continue
        assert not mask(R) & (attack(x,1) | attack(v,2))

def zeros(parity,index):
    return sum(1<<(2*j+parity) for j in range(4) if not (index>>j)&1)
for p,idx in [(0,9),(0,10),(0,11)]+[(1,i) for i in range(5,8)]:
    z=zeros(p,idx)
    assert (z in cyclic_masks) == ((p,idx)==(0,10))
for x in [0,2,4]:
    assert all(zeros(1,x+1+8*i) not in cyclic_masks for i in range(2))
for a in [0,1,4]:
    for j in range(a+1, 7):
        for h in range(2):
            if zeros(0,j+8*h) in cyclic_masks:
                assert (j,h) in [(2,1),(5,0),(5,1)]
print("Only even counters 2 and 5 can be skipped within the same subblock.")

def omitted(r,p,i):
    P={a for a in range(r-1) if a%2==p}
    Q=set(range(r-1))-P
    X={a for a in P if not (i>>(a//2))&1}
    def nbr(d):
        return {x+delta for x in X for delta in [d,-d] if x+delta>=0}
    table = {
        (0,9):("", ""), (0,10):("04",""), (0,11):("04","1"),
        (1,3):("1","02"), (1,4):("",""), (1,5):("3","0"),
        (1,6):("1","4"), (1,7):("13","024")
    }
    left, right = table[p,i%16]
    assert P-nbr(2) == set(map(int,left))
    assert Q-nbr(1) == set(map(int,right))
    if (p,i%16) in [(0,9),(1,5)]:
        assert {x+delta for x in Q for delta in [1,-1] if x+delta>=0}-nbr(2) <= ({3} if p else set())
    for y in P-X:
        if y>=12:
            assert {y-2,y+2} <= nbr(2)
            assert {y-1,y+1} <= nbr(1)

def choices(indices):
    yield 0
    for j,k in enumerate(indices):
        for n in choices([i for i in indices[j+1:] if i>=k+3]):
            yield (1<<k)|n
for r in range(16,39):
    for h in choices(list(range(7,(r-8)//2+1))):
        for i in range(9,12):
            omitted(r,0,h+i)
        for i in range(5,8):
            omitted(r,1,h+i)
print("All decorations for 16 <= r <= 38 passed the coverage checks.")

from hashlib import sha256
print("Cycle states SHA-256:",sha256(repr(sorted(cycles)).encode("ascii")).hexdigest())
