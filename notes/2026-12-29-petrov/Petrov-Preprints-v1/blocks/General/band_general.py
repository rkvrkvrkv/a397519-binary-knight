"""Finite consistency tests and explicit bounds. Python 3.10+, standard library."""
from itertools import product, permutations, combinations
from math import comb
from fractions import Fraction
from random import Random

def insist(cond, *data):
    if not cond:
        raise AssertionError(data)

def types(d, n):
    if n == 1:
        yield (d,)
    else:
        for i in range(d+1):
            for rest in types(d-i, n-1):
                yield (i,)+rest

def bounds(d, verify=False):
    """Count all types with a sign change. Only finite d in these tests."""
    M = comb(2*d-1, d)
    D = [0]*d
    total = 0
    cross = 0
    all_types = []
    for x in types(d,d):
        v = tuple(r-sum(x[:r]) for r in range(1,d))
        if min(v)<0<max(v):
            cross += 1
            for r,t in enumerate(v,1):
                D[r]+=abs(t)
        if verify:
            all_types.append(x)
        total += 1
    insist(total==M)
    T = [0] + [(d*(d-1)+d-r-1)//(d-r) for r in range(1,d)]
    L = [0] + [T[r]-1+2*r+2*D[r] for r in range(1,d)]
    g = [[d*min(i,r)-i*r for r in range(1,d)] for i in range(d+1)]
    U = [sum(a*b for a,b in zip(row,L[1:])) for row in g]
    for r in range(1,d):
        insist(2*U[r]-U[r+1]-U[r-1]==d*L[r])
        cnt = [comb(k+r-1,r-1)*comb(d-k+d-r-1,d-r-1) for k in range(d+1)]
        insist(sum(cnt)==M)
        insist(sum(k*v for k,v in enumerate(cnt))==M*r)
        insist((d+1)*sum((k-r)**2*v for k,v in enumerate(cnt))==2*M*r*(d-r))
        for x in all_types:
            delta = [x[j+1]-x[j] for j in range(d-1)]
            insist(sum(t*y for t,y in zip(g[r],delta))==d*(r-sum(x[:r])))
    return M,T[1:],D[1:],U[1]//d,U[-2]//d,cross

def test_rounding(rng,d,steps):
    """Test the update with exact rational arithmetic and changing active sets."""
    V = [tuple(r-sum(x[:r]) for r in range(1,d)) for x in types(d,d)]
    V = [v for v in V if min(v)<0<max(v)]
    z=[Fraction(0)]*len(V)
    # max gain over all suffixes of the current active interval
    gain=[0]*(d-1)
    D=[sum(abs(v[i]) for v in V) for i in range(d-1)]
    updates=0
    for _ in range(steps):
        S = rng.sample(range(len(V)), rng.randint(2,min(len(V),10)))
        weights = {a:rng.randint(1,7) for a in S}
        I = [i for i in range(d-1) if sum(weights[a]*V[a][i] for a in S)<=0]
        direct = [a for a in S if all(V[a][i]<=0 for i in I)]
        if direct:
            a = direct[0]
        else:
            S = [a for a in S if any(V[a][i]<0 for i in I)]
            rho,a = min((z[b]/weights[b],b) for b in S)
            for b in S:
                z[b]-=rho*weights[b]
            z[a]+=1
            insist(all(0<=z[b]<=1 for b in S))
            updates+=1
        for i in range(d-1):
            gain[i]=max(0,gain[i]+V[a][i]) if i in I else 0
            insist(gain[i]<=D[i])
    return updates

def test_mix(rng,d,N):
    """Generate an arbitrary rectangular suffix with d ones in each row.
    Draw injections independently, then find via an independent assignment
    DP a single matching maximizing all nested cumulative scores.
    """
    T = bounds(d)[1]
    sigma = [0] + [rng.randint(t,t+2) for t in T]
    sigma[1] += (-sum(r*c for r,c in enumerate(sigma)))%d
    total = sum(r*c for r,c in enumerate(sigma))
    N = max(N,total//d)
    sigma.append(N-total//d)
    levels = [r for r,c in enumerate(sigma) for _ in range(c)]
    rng.shuffle(levels)
    cols = []
    pos = 0
    for t in levels:
        cols.append({(pos+i)%N for i in range(t)})
        pos += t
    # Random 2 by 2 switches, preserving all margins
    for _ in range(3*N*d):
        a,b = rng.sample(range(len(cols)),2)
        X,Y = cols[a]-cols[b], cols[b]-cols[a]
        if X and Y:
            x,y = rng.choice(sorted(X)),rng.choice(sorted(Y))
            cols[a] ^= {x,y}
            cols[b] ^= {x,y}
    # For every slot keep the candidate columns reachable by it.
    arcs = [{b:{b} for b,c in enumerate(cols) if i in c} for i in range(N)]
    for a,A in enumerate(cols):
        for b,B in enumerate(cols):
            if len(A)<len(B):
                x = sorted(A-B)
                y = rng.sample(sorted(B-A),len(x))
                for i in y:
                    arcs[i][b].add(a)
    totals = [0]*d
    for i,options in enumerate(arcs):
        insist(len(options)==d)
        # DP over subsets of occupied slots, processing targets by level.
        masks = {0}
        prev = 0
        for r in range(1,d+1):
            for a,l in enumerate(levels):
                if l != r:
                    continue
                # Add at most one matching edge per target
                old = list(masks)
                for j,targets in enumerate(options.values()):
                    if a in targets:
                        masks.update(m | (1<<j) for m in old)
            size = max(m.bit_count() for m in masks)
            # Retain exactly those partial matchings maximizing this prefix
            masks = {m for m in masks if m.bit_count()==size}
            if r<d:
                totals[r]+=size
            prev=size
        insist(prev==d)
    for r in range(1,d):
        insist(d*(totals[r]-r*N) >= r*(sigma[r]*(d-r)-d*(d-1)),sigma,N,r,totals)

if __name__=="__main__":
    for d in range(2,11):
        M,T,D,l,r,c = bounds(d,d<=7)
        print(f"d={d} types={M} crossing={c} T={T} D={D} offsets=[-{l},{r}]")
    rng = Random(26032026)
    for d in range(4,8):
        updates=test_rounding(rng,d,2000)
        print(f"rounding d={d} steps=2000 scaled_updates={updates}")
    for d in range(2,7):
        for t in range(10):
            test_mix(rng,d,10+d*d+t)
    print("PASS 50 joint averaging tests")
