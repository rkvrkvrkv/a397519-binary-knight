"""Finite check independent of the backward argument in Section 12A."""
def attack(x,d): return x<<d|x>>d
def good(x): return all(x & p != p for p in (3,18,13))
def free(q): return 31&~(attack(q[0],1)|attack(q[1],2))
A=[x for x in range(128) if good(x)]
V={(a,b)for a in A for b in A if not attack(a,2)&b and good(free((a,b)))}
start={s for s in V if free(s)&5==5}
stop={s for s in V if free(s)&9==9}
queue=list(start)
reached=set(start)
while queue:
    a,b=queue.pop()
    for c in A:
        if not attack(a,1)&c and (b,c) in V and (b,c) not in reached:
            reached.add((b,c))
            queue.append((b,c))
assert not reached&stop
print('States, 02 starts, 03 targets, reachable states:',len(V),len(start),len(stop),len(reached))
assert (len(V),len(start),len(stop),len(reached))==(824,224,80,540)
assert all(attack(3,d)&~attack(13,3-d)==0 for d in (1,2))
