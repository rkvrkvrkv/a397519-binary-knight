"""Finite checks for Dilation.md, Python 3.10+ and the standard library only."""
from decimal import Decimal as D, getcontext
from collections import Counter
if not __debug__:
    raise RuntimeError("Run without -O.")
getcontext().prec = 65

def graph(p, q):
    # States able to reach 0 lie within these two bounds.
    low, high = -((3*q-2*p)//3), (3*p-2*q)//3
    frontier = [0]
    seen = {0}
    out, rev = {}, {}
    for a in frontier:
        out[a] = []
        for x in (2, 3):
            for y in (2, 3):
                b = 4*a+q*x-p*y
                if low <= b <= high:
                    out[a].append(b)
                    rev.setdefault(b, []).append(a)
                    if b not in seen:
                        seen.add(b)
                        frontier.append(b)
    todo, good = [0], {0}
    for b in todo:
        for a in rev.get(b, []):
            if a not in good:
                todo.append(a)
                good.add(a)
    return {a: sorted(b for b in out[a] if b in good) for a in sorted(good)}

def rows(g, start, n):
    d = Counter({start:1})
    yield d
    for _ in range(n):
        nxt = Counter()
        for a, v in d.items():
            for b in g[a]:
                nxt[b] += v
        d = nxt
        yield d

G = graph(61,49)
assert G == {-5:[5],-4:[9],0:[25],5:[-4],8:[-4,8],9:[0,12],11:[8,20],
             12:[12,24],15:[24],20:[-5],24:[11],25:[15]}
for a in G:
    w = list(rows(G,a,13))
    assert set(w[13]) == set(G)
    assert all(set(w[3]) - {c} for c in (0,12))

# Isolate the root with rational integer comparisons.
def sign(x,y):
    return x**6 - x**5*y - x**3*y**3 - x*y**5 + y**6
b = 10**55
lo,hi = 3*b//2,2*b
while hi-lo > 1:
    m = (lo+hi)//2
    if sign(m,b) <= 0:
        lo = m
    else:
        hi = m
assert sign(lo,b) < 0 < sign(hi,b)
t = D(lo)/b
v = dict(zip(G,[t,t**3,1,t**2,t**3/(t-1),t**4,t**4,t**3/(t-1),t**2,1,t**3,t]))
w = {a: D(1) if a in (-5,0,5,15,20,25) else
     t**4/(t-1)**2 if a in (8,12) else t**5 for a in G}
pi = {a:w[a]/sum(w.values()) for a in G}
for a in G:
    assert abs(sum(v[c] for c in G[a]) - t*v[a]) < D('1e-50')
    assert abs(sum(pi[c]*v[a]/(t*v[c]) for c in G if a in G[c]) - pi[a]) < D('1e-50')
print('Graph, positive thirteenth power and three-step condition verified.')
print('Root bracket numerators:',lo,hi,'denominator',b)
print('Decimal cross-checks, rounded')
print(f'lambda = {t:.25f}, square = {t*t:.25f}')
print(f'pi_0 = {pi[0]:.23f}, pi_12 = {pi[12]:.23f}')
print(f'Leading constant = {pi[0]**2/(2*(1-pi[12]**2)):.23f}')

N = 100
W = {a:list(rows(G,a,N)) for a in (0,12)}
def dilation(s,k):
    if k < 3*s:
        return 0
    z = 1
    for j in range(s):
        m = (k+s-1-j)//s
        z *= W[12 if (j-k)%s else 0][m][12 if j else 0]
    return z

for s in (1,2,3):
    u = 4**s
    g = graph(u**3-u+1,u**3-u**2+1)
    for k,d in enumerate(rows(g,0,N)):
        if k:
            assert d[0] == dilation(s,k)
    print(f's = {s}, {len(g)} states, exact agreement at lengths 1 to {N}')
