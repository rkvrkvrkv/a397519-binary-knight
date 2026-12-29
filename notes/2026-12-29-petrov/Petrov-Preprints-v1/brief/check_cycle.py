"""Constructive checks for the connected-exception lemma and its corollary.

No external packages. Each ball has its own ID. Negative eps means that an
exceptional entry is m-1. Assertions check the sign convention throughout.
"""
from collections import Counter, defaultdict, deque
from random import Random


def split(ids, left, right, degree):
    """Split a regular bipartite multigraph on the given IDs into matchings."""
    adj = defaultdict(lambda: defaultdict(list))
    for e in ids:
        adj[left[e]][right[e]].append(e)
    assert set(Counter(left[e] for e in ids).values()) == {degree}
    assert set(Counter(right[e] for e in ids).values()) == {degree}
    for _ in range(degree):
        mate = {}

        def augment(u, seen):
            for v, edges in adj[u].items():
                if not edges or v in seen:
                    continue
                seen.add(v)
                if v not in mate or augment(mate[v], seen):
                    mate[v] = u
                    return True
            return False

        for u in adj:
            assert augment(u, set())
        yield [adj[u][v].pop() for v, u in mate.items()]


def initial(balls, n, k):
    """Realize Lemma 3.5. Split owners into packets of n. Give every
    incomplete packet one new ball of each dummy color to make it full.
    The number of incomplete packets is n when k is not divisible by n.
    """
    by_owner = defaultdict(list)
    for e, (u, v) in balls.items():
        by_owner[u].append(e)
    assert set(by_owner) == set(range(n))
    assert Counter(c for _,c in balls.values()) == {c:n for c in range(k)}
    left, right = {}, {}
    for u, ids in by_owner.items():
        assert len(ids) == k
        for j, e in enumerate(ids):
            left[e] = (u, j//n)
            right[e] = balls[e][1]
        for j in range((-k) % n):
            dummy = ('new',u,j)
            left[dummy] = (u,k//n)
            right[dummy] = k+j
    labels = {}
    for x, match in enumerate(split(list(left), left, right, n)):
        for e in match:
            if e in balls:
                labels[e] = x
    return labels


def component(adj, x):
    found, stack = {x}, [x]
    while stack:
        for y in adj[stack.pop()]:
            if y not in found:
                found.add(y)
                stack.append(y)
    return found


def connected(balls, n, k, eps):
    """All vertices 0..n-1 are owners, n..2n-1 are labels."""
    assert 2 <= abs(eps) < n and (k-eps) % n == 0
    m, sign = (k-eps)//n, 1 if eps > 0 else -1
    labels = initial(balls,n,k)
    steps = 0
    while True:
        tab = Counter((u,labels[e]) for e,(u,c) in balls.items())
        at = {(c,labels[e]):e for e,(u,c) in balls.items()}
        assert len(at) == n*k == len(labels)
        adj = [set() for _ in range(2*n)]
        for u in range(n):
            for t in range(n):
                assert tab[u,t] in (m,m+sign)
                if tab[u,t] != m:
                    adj[u].add(n+t)
                    adj[n+t].add(u)
        assert all(len(s) == abs(eps) for s in adj)
        seen = component(adj,n)
        if len(seen) == 2*n:
            return labels,adj,steps
        x,y = 0, next(t for t in range(n) if n+t not in seen)
        arcs = defaultdict(list)
        for c in range(k):
            a,b = at[c,x],at[c,y]
            arcs[balls[a][0]].append((balls[b][0],a,b))
        root = next(i for i in range(n) if tab[i,x] > tab[i,y])
        pred = {root:None}
        todo = deque([root])
        while todo:
            u = todo.popleft()
            if tab[u,x] < tab[u,y]:
                break
            for v,a,b in arcs[u]:
                if v not in pred:
                    pred[v] = (u,a,b)
                    todo.append(v)
        else:
            raise AssertionError("no deficit was reached")
        while u != root:
            u,a,b = pred[u]
            labels[a], labels[b] = y,x
        steps += 1
        assert steps < n


def canonical(balls,n,k,eps):
    assert abs(eps)==2
    labels,adj,steps = connected(balls,n,k,eps)
    # Label 0 meets owners 0 and 1. Owner 1 next meets label -1, etc.
    owner = min(adj[n])
    order, renum = {},{}
    label = n
    for i in range(n):
        order[owner] = i
        renum[label-n] = (-i) % n
        owner, = adj[label] - {owner}
        label, = adj[owner] - {label}
    assert len(order)==len(renum)==n
    cells = defaultdict(list)
    for e,(u,v) in balls.items():
        cells[order[u], renum[labels[e]]].append(e)
    for i in range(n):
        for j in range(n):
            extra = (eps//2) if (i+j)%n in (0,1) else 0
            assert len(cells[i,j])==(k-eps)//n + extra
    return cells,steps


def group_trial(rng,n,k,eps,g):
    """Generate distinct random arrays in the groups. Do not prescribe
    the layers before generation. Verify the final physical swaps directly.
    """
    inventory, layers = {}, {}
    steps = 0
    for h in range(g):
        colors = list(range(k))*(g*n)
        rng.shuffle(colors)
        balls, left, right = {}, {}, {}
        count = Counter()
        for pos,c in enumerate(colors):
            u = pos//(g*k)
            e = len(inventory)
            inventory[e] = (h*n+u,h*k+c)
            balls[e] = u,c
            left[e] = (u,pos% (g*k)//g)
            right[e] = (c,count[c]//g)
            count[c] += 1
        for partner,ids in enumerate(split(list(balls),left,right,g)):
            layers[h,partner],moves = canonical({e:balls[e] for e in ids},n,k,eps)
            steps += moves
    involution = {}
    for (h,p), cells in layers.items():
        for (i,j), ids in cells.items():
            reverse = layers[p,h][j,i]
            assert len(ids)==len(reverse)
            for a,b in zip(ids,reverse):
                involution[a]=b
    assert set(involution)==set(inventory)
    assert all(involution[b]==a for a,b in involution.items())
    assert Counter((inventory[b][0],inventory[a][1]) for a,b in involution.items()) == {
        (u,c):1 for u in range(g*n) for c in range(g*k)
    }
    return steps


def main():
    if not __debug__:
        raise SystemExit("Run without -O so that all assertions are enabled.")
    rng = Random(29122026)
    count = switches = 0
    for n in range(3,13):
        for d in range(2,n):
            for eps in (d,-d):
                for _ in range(4):
                    k = n+eps
                    colors = list(range(k))*n
                    rng.shuffle(colors)
                    balls = {i:(i//k,c) for i,c in enumerate(colors)}
                    _,_,s = connected(balls,n,k,eps)
                    switches += s
                    count += 1
    print(f"Connected graph: {count} test cases, {switches} mergers")
    cnt = total = 0
    for n in (4,5,6,7,8):
        for eps in (-2,2):
            for g in (1,2,3,4):
                for _ in range(6):
                    total += group_trial(rng,n,n+eps,eps,g)
                    cnt += 1
    print(f"Grouped deals: {cnt} complete swap checks, {total} mergers")
    print("Constructive tests only. See the note for the general proof.")


if __name__ == '__main__':
    main()
