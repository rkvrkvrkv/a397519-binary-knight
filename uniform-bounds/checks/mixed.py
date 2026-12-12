"""Finite graph and low counter checks for Sections 8-11. Python 3, no dependencies."""
from collections import defaultdict

def mask(s):
    return sum(1 << int(i) for i in s)
def attack(a, d):
    return (a << d) | (a >> d)
def has(a,b):
    return (a & b) == b

pairs = [mask(s) for s in "01 03 05 07 12 14 16 25".split()]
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
assert len(masks) == 64 and len(graph) == 446
assert sum(map(len,graph.values())) == 4050
assert cycles == {(v,v) for v in (17,34,68,132)}
assert {(u,v) for u in cycles for v in graph[u] if v in cycles} == {(u,u) for u in cycles}
print("64 masks, 446 active states, 4050 directed edges.")
print("Cycle states:", sorted(cycles))

def zeros(parity,index):
    return sum(1<<(2*j+parity) for j in range(4) if not (index>>j)&1)
for p,idx in [(0,9),(0,10),(0,11)]+[(1,i) for i in range(3,8)]:
    z=zeros(p,idx)
    assert ((z,z) in cycles) == ((p,idx)==(0,10))
for x in [0,2,4]:
    assert all((zeros(1,x+1+8*i),)*2 not in cycles for i in range(2))
for a in [0,1,4]:
    for j in range(a+1, 7):
        for h in range(2):
            if (zeros(0,j+8*h),)*2 in cycles:
                assert (j,h) in [(2,1),(5,0)]
print("Only even counters 2 (bit 6 one) and 5 (bit 6 zero) can be skipped.")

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
    if (p,i%16) in [(0,9),(1,3)]:
        assert {x+delta for x in Q for delta in [1,-1] if x+delta>=0}-nbr(2) <= ({1} if p else set())
    for y in P-X:
        if y>=12:
            assert {y-2,y+2} <= nbr(2)
            assert {y-1,y+1} <= nbr(1)

def choices(indices):
    yield 0
    for j,k in enumerate(indices):
        for n in choices([i for i in indices[j+1:] if i>=k+3]):
            yield (1<<k)|n
for r in range(14,39):
    for h in choices(list(range(6,(r-8)//2+1))):
        for i in range(9,12):
            omitted(r,0,h+i)
        for i in range(3,8):
            omitted(r,1,h+i)
print("All decorations for 14 <= r <= 38 passed the coverage checks.")
