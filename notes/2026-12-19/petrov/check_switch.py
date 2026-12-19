#!/usr/bin/env python3
"""Independent finite checks for the two-label switch and the printed example.

Enumerate reachable changes of incidence by subset sums. No directed
path search, arc contraction, graph isomorphism, or original verifier.
All vertices and physical slot numbers are zero-based.
"""
from pathlib import Path
from itertools import combinations_with_replacement, permutations, product
from collections import Counter
import json
import hashlib
from math import comb, factorial


def require(condition, reason):
    if not condition:
        raise ValueError(reason)


def published_example():
    content = Path(__file__).with_name("example.json").read_bytes()
    blob = hashlib.sha1(f"blob {len(content)}\0".encode() + content).hexdigest()
    require(blob == "4cd15895313f320b21d5f513e35162e3eb12d10c", "upstream example changed")
    x = json.loads(content)
    n, k = x["n"], x["k"]
    source = x["initial"]
    require(len(source) == n*k and Counter(source) == {c:n for c in range(k)}, "wrong colours")
    mate = list(range(n*k))
    for i, j in x["exchanges"]:
        require(0 <= i < j < n*k and i//k != j//k, "invalid swap")
        require(mate[i] == i and mate[j] == j, "ball used twice")
        mate[i], mate[j] = j, i
    require(all(mate[mate[i]] == i for i in range(n*k)), "not an involution")
    dest = [source[i] for i in mate]
    require(dest == x["final"], "wrong final colours")
    require(all(sorted(dest[i*k:(i+1)*k]) == list(range(k)) for i in range(n)), "failed owner")
    print(f"upstream example {n} x {k}: {len(x['exchanges'])} disjoint swaps, "
          f"{sum(i == j for i,j in enumerate(mate))} fixed slots, every owner verified")


def endpoint_sets(n, arcs):
    excess = [0]*n
    for u,v in arcs:
        excess[u] += 1
        excess[v] -= 1
    if not all(-1 <= h <= 1 for h in excess):
        return None
    return tuple(i for i,h in enumerate(excess) if h > 0), tuple(i for i,h in enumerate(excess) if h < 0)


def all_changes(n, arcs):
    """Integer encoding of vectors on [-k,k]^n. Base 2k+1 prevents aliases."""
    w = [(2*len(arcs)+1)**i for i in range(n)]
    reachable = {0}
    for u,v in arcs:
        delta = w[u]-w[v]
        reachable |= {r + delta for r in reachable}
    return w, reachable


def leaves(arc, mask):
    u,v = arc
    return ((mask >> u) & 1) and not ((mask >> v) & 1)


def cut_capacities(n, arcs):
    return [(mask, sum(leaves(e, mask) for e in arcs)) for mask in range(1, (1<<n)-1)]


def cut_test(caps, matching):
    return all(sum(leaves(e, mask) for e in matching) <= cap for mask,cap in caps)


def test_instance(n, arcs):
    ends = endpoint_sets(n, arcs)
    if ends is None:
        return None
    X,Y = ends
    w, reachable = all_changes(n, arcs)
    # Check every bijection. A single bijection must work for all subsets.
    ok = 0
    count = 0
    caps = cut_capacities(n, arcs)
    for dest in permutations(Y):
        allowed = {0}
        for u,v in zip(X,dest):
            allowed |= {r + w[u]-w[v] for r in allowed}
        require(len(allowed) == 1 << len(X), "endpoint alias")
        count += len(allowed)
        matches_cut = cut_test(caps, list(zip(X,dest)))
        require((allowed <= reachable) == matches_cut, f"cut mismatch for {arcs} and {dest}")
        if allowed <= reachable:
            ok += 1
    universal_cut = all(
        min(sum((mask>>u)&1 for u in X), sum(1-((mask>>v)&1) for v in Y)) <= cap
        for mask,cap in caps
    )
    require((ok == factorial(len(Y))) == universal_cut, "all-pairings mismatch")
    require(ok > 0, f"no matching for {arcs}")
    return len(X), count, ok


def small(n, maxk):
    """All labelled vertices, unordered arc multisets. Loops and repeats included."""
    arcs = list(product(range(n), repeat=2))
    examined = 0
    hist = Counter()
    checks = 0
    for k in range(maxk+1):
        for edges in combinations_with_replacement(arcs,k):
            examined += 1
            r = test_instance(n, edges)
            if r is not None:
                hist[r[0]] += 1
                checks += r[1]
    require(examined == comb(n*n+maxk, maxk), "scope mismatch")
    print(f"n={n} k=0..{maxk}: {examined} multisets, {sum(hist.values())} unit imbalance, "
          f"matching sizes {dict(sorted(hist.items()))}, {checks} matching/subset tests")


def bottleneck():
    """A 10-owner colour assignment where every single switch works
    for a specified pairing but one two-pair switch fails."""
    n,k = 10,15
    A = {0,1,7,8}
    # These first five arcs already form a matching. Append a directed cycle.
    first = [(0,7),(1,8),(2,5),(3,6),(4,9)]
    cycle = [0,1,7,8,2,3,4,5,6,9]
    arcs = first + list(zip(cycle,cycle[1:]+cycle[:1]))
    # Realize the two columns in an actual auxiliary assignment. Each label
    # column has one owner for each of the 15 original colours.
    columns = [list(c) for c in zip(*arcs)]
    for j in range(2,n):
        columns.append([x for x in range(n) for _ in range(1+(x+j)%2)])
    require(all(len(c)==k for c in columns), "wrong column length")
    require(all(Counter(x for j in range(n) for x in columns[j])[v]==k for v in range(n)), "owner count")
    require(all(sorted(Counter(c)[x] for x in range(n))==[1]*5+[2]*5 for c in columns), "column margin")
    require(all(sorted(Counter(c)[x] for c in columns)==[1]*5+[2]*5 for x in range(n)), "row margin")
    require(sum(u in A and v not in A for u,v in arcs)==1, "wrong cut")
    X,Y = endpoint_sets(n, arcs)
    require((X,Y) == (tuple(range(5)),tuple(range(5,10))), "wrong imbalances")
    w, reachable = all_changes(n, arcs)
    # Independent literal orientation enumeration to validate set coding.
    literal = set()
    for mask in range(1<<k):
        row = [0]*n
        for i,(u,v) in enumerate(arcs):
            if (mask>>i)&1:
                row[u] += 1
                row[v] -= 1
        literal.add(tuple(row))
    encoded = {sum(a*b for a,b in zip(w,v)) for v in literal}
    require(encoded == reachable and len(encoded)==len(literal), "orientation cross-check")
    require(all(w[u]-w[v] in reachable for u in X for v in Y), "not all singletons")
    require(w[0]-w[5]+w[1]-w[6] not in reachable, "bad pair actually works")
    require(all(sum(w[x]-w[y] for i,(x,y) in enumerate(first) if (mask>>i)&1) in reachable
                for mask in range(32)), "displayed full matching failed")
    _, tests, ok = test_instance(n, arcs)
    require(ok == 84, "bottleneck count mismatch")
    print(f"10 x 15 bottleneck: {1<<k} orientations, {len(literal)} different changes, "
          f"{tests} pairing/subset tests. All 120 pass singles, {ok} pass all subsets.")
    print("Bad pairing i -> i+5 cannot switch {0,1}. Good matching", first)
    return ok


if __name__ == "__main__":
    published_example()
    small(3,8)
    small(4,7)
    bottleneck()
    print("Cut tests and subset-sum results agree on every tested pairing. OK")
