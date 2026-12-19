#!/usr/bin/env python3
"""Compute maximum multiplicative Sidon subsets in the base-four example."""
from collections import defaultdict
from functools import lru_cache
from itertools import combinations
from math import gcd
import argparse
from check import words, raw_collisions


def divisors(x):
    # All positive divisors of one small word.
    D = [1]
    p = 2
    while p*p <= x:
        power, add = 1, []
        while not x % p:
            x //= p
            power *= p
            add.extend(q*power for q in D)
        D.extend(add)
        p = 3 if p == 2 else p+2
    if x > 1:
        D.extend([q*x for q in D])
    return D


def sparse(a):
    # Every collision has an orientation with numerator < 2^k.
    rows = defaultdict(list)
    for x in a:
        for p in divisors(x):
            if p < len(a):
                rows[x//p].append(p)
    pairs = defaultdict(list)
    for h, row in rows.items():
        for q,p in combinations(sorted(row),2):
            if gcd(p,q) == 1:
                pairs[p,q].append(h)
    out = set()
    for (p,q), row in pairs.items():
        for c,h in combinations(row,2):
            f = tuple(sorted((p*c,q*h)))
            g = tuple(sorted((p*h,q*c)))
            assert f != g
            out.add(tuple(sorted((f,g))))
    return out


def components(edges):
    incident = defaultdict(set)
    unseen = set(edges)
    for edge in edges:
        for x in edge:
            incident[x].add(edge)
    while unseen:
        stack = [min(unseen)]
        unseen.remove(stack[0])
        block = []
        while stack:
            e = stack.pop()
            block.append(e)
            for x in e:
                new = unseen.intersection(incident[x])
                unseen.difference_update(new)
                stack.extend(new)
        yield sorted(block)


def minimum_deletion(edges):
    # Exact hitting set. A state is a bit mask of edges still present.
    col = defaultdict(int)
    for i,edge in enumerate(edges):
        for x in edge:
            col[x] |= 1 << i

    linked = [0]*len(edges)
    for i,edge in enumerate(edges):
        for x in edge:
            linked[i] |= col[x]

    @lru_cache(100000)
    def cover(mask):
        if not mask:
            return ()
        # Newly disconnected components can be optimized separately.
        first = block = mask & -mask
        todo = first
        while todo:
            bit = todo & -todo
            new = linked[bit.bit_length()-1] & mask & ~block
            block |= new
            todo = (todo ^ bit) | new
        if block != mask:
            return cover(block) + cover(mask ^ block)
        # Work first on the edge with the fewest undominated choices.
        todo, best = mask, 5
        while todo:
            bit = todo & -todo
            todo ^= bit
            edge = edges[bit.bit_length()-1]
            subsets = {x: mask & col[x] for x in edge}
            # If y hits every remaining edge containing x, exchanging x for y
            # can only help. Keep one representative for equal sets.
            options = [x for x in edge if not any(
                (subsets[x] | subsets[y]) == subsets[y]
                and (subsets[x] != subsets[y] or y < x) for y in edge)]
            if len(options) < best:
                candidates, best = options, len(options)
                if best == 1:
                    break
        return min(((x,) + cover(mask & ~col[x]) for x in candidates),
                   key=lambda a:(len(a), a))

    answer = set(cover((1<<len(edges))-1))
    cover.cache_clear()
    assert all(answer.intersection(e) for e in edges)
    return answer


def exhaustive_deletion(edges):
    universe = sorted(set().union(*edges))
    for k in range(len(universe)+1):
        for s in combinations(universe,k):
            if all(set(s).intersection(e) for e in edges):
                return k


def crosscheck_milp(edges, removed):
    # Optional numerical cross-check on all edges at once, with HiGHS.
    # This shares the collision list. It does not certify that enumeration.
    import numpy as np
    from scipy.optimize import LinearConstraint, milp
    vertices = sorted(set().union(*edges))
    index = {x:i for i,x in enumerate(vertices)}
    matrix = np.zeros((len(edges), len(vertices)))
    for i,edge in enumerate(sorted(edges)):
        for x in edge:
            matrix[i, index[x]] = 1
    result = milp(np.ones(len(vertices)), integrality=1,
                  constraints=LinearConstraint(matrix, lb=1),
                  options={'mip_rel_gap':0})
    assert result.success and round(result.fun) == len(removed)
    assert round(result.mip_dual_bound) == len(removed)
    hit = {x for x,c in zip(vertices, result.x) if c > 0.5}
    assert len(hit) == len(removed) and all(hit.intersection(e) for e in edges)


def solve(k, milp_check=False):
    a = words(4,2,3,k)
    collisions = sparse(a)
    if k <= 10:
        assert collisions == raw_collisions(a)[0]
    edges = {tuple(sorted(set(f+g))) for f,g in collisions}
    removed, size = set(), []
    for part in components(edges):
        hit = minimum_deletion(part)
        if len(set().union(*part)) <= 15:
            assert len(hit) == exhaustive_deletion(part)
        assert not hit.intersection(removed)
        removed.update(hit)
        size.append(len(part))
    assert all(removed.intersection(e) for e in edges)
    if milp_check:
        crosscheck_milp(edges, removed)
    return a, collisions, removed, size


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--stop', type=int, default=13, choices=range(7,16))
    parser.add_argument('--list', action='store_true', help='print an optimum deletion set')
    parser.add_argument('--milp', action='store_true', help='also verify the optimum with SciPy/HiGHS')
    args = parser.parse_args()
    print('k words collisions components max_edges deleted max_Sidon')
    for k in range(7, args.stop+1):
        a, rows, deleted, sizes = solve(k, args.milp)
        print(k, len(a), len(rows), len(sizes), max(sizes), len(deleted),
              len(a)-len(deleted), flush=True)
        if args.list:
            print('remove', *sorted(deleted))
