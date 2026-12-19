#!/usr/bin/env python3
"""Exhaustive finite checks of the simultaneous-prefix argument. Python 3.10+."""
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement
from math import gcd
import argparse

if not __debug__:
    raise RuntimeError("Run without -O. These checks use assertions.")


def lengths(x, b):
    k = 0
    while x:
        x //= b
        k += 1
    return k


def order(x, b):
    assert x
    s = 0
    while x % b == 0:
        x //= b
        s += 1
    return s


def words(b, d, e, k):
    a = [d, e] if d else [e]
    for _ in range(k - 1):
        a = [b*x + y for x in a for y in (d, e)]
    return a


def normalize(x, b, d, e):
    if d:
        return x
    x //= e
    return x // b**order(x, b)


def raw_collisions(a):
    # All unordered products, with squares. Independent of reduced ratios.
    seen, pairs, maximum = {}, defaultdict(list), 1
    for x, y in combinations_with_replacement(a, 2):
        z = x*y
        if z in seen:
            if z not in pairs:
                pairs[z].append(seen[z])
            pairs[z].append((x, y))
            maximum = max(maximum, len(pairs[z]))
        else:
            seen[z] = (x, y)
    return {tuple(sorted((f, g))) for row in pairs.values()
            for f, g in combinations(row, 2)}, maximum


def via_ratios(a):
    # Independent enumeration on original (untrimmed) words.
    # Here we do not use the small-numerator cutoff or a digit test.
    groups, out = defaultdict(list), set()
    for x, y in combinations(a, 2):
        g = gcd(x, y)
        groups[x//g, y//g].append((x, y))
    for group in groups.values():
        for (x, y), (u, v) in combinations(group, 2):
            f, g = tuple(sorted((x, v))), tuple(sorted((y, u)))
            assert f != g and x*v == y*u
            out.add(tuple(sorted((f, g))))
    return out


def sign_of(x, y, b):
    g = gcd(x, y)
    x, y = x//g, y//g
    assert gcd(x*y, b) == 1
    if (x-y) % b == 0:
        return 1
    assert (x+y) % b == 0
    return -1


def delay_tree(row, b, n, m, l, sigma, s, stats):
    # Rows are (u,v,w,q). The low n digits of v and q are known.
    def bit(x, j):
        return x//b**j % b

    assert len({v % b**m for u, v, w, q in row}) == len(row)

    def visit(a, i):
        if i == m:
            assert len(a) == 1
            return [0]
        children = defaultdict(list)
        for r in a:
            children[bit(r[1], i)].append(r)
        if len(children) == 1:
            return [2*x for x in visit(a, i+1)]
        stats['tail splits'] += 1
        assert i+s < l and len(children) == 2
        left, right = children.values()

        def z(group, j):
            return {bit(w, j)-sigma*bit(v, j) for u, v, w, q in group}

        for j in range(i+s):
            assert len(z(a, j)) == 1
        assert len(z(left, i+s)) == len(z(right, i+s)) == 1
        assert len(z(a, i+s)) == 2
        if len({bit(v, i+s) for u, v, w, q in left}) != 1:
            left, right = right, left
        assert len({bit(v, i+s) for u, v, w, q in left}) == 1
        return ([2*x + 1 for x in visit(left, i+1)]
                + [2*x for x in visit(right, i+1)])

    labels = visit(row, n)
    assert len(labels) == len(set(labels)) == len(row)
    assert not any(x & (x >> s) for x in labels)
    # Pair consecutive vertices in the chains i, i+s, i+2s, ...
    r = m-n
    h = sum(len(range(j, r, s)) % 2 for j in range(s))
    assert h <= s and len(row) <= 3**((r-h)//2) * 2**h


def obstruction(x, b, l):
    D = gcd(x, b**l)
    h = 0
    while b**h % D:
        h += 1
    assert h <= l
    return D, h


def audit(b, d, e, k, stats):
    a = words(b, d, e, k)
    collisions, maximum = raw_collisions(a)
    assert collisions == via_ratios(a)
    squares = sum(f[0] == f[1] or g[0] == g[1] for f,g in collisions)
    if squares:
        assert (b,d,e) == (3,1,2)
    ordered = Counter(x*y for x in a for y in a)
    energy = sum(m*m for m in ordered.values())
    assert energy == 2*len(a)**2-len(a)+8*len(collisions)-4*squares
    del ordered
    stats['square conflicts'] += squares
    stats['alphabets and lengths'] += 1
    stats['products with repetition'] += len(a)*(len(a)+1)//2
    stats['collisions'] += len(collisions)
    trimmed = {x:normalize(x, b, d, e) for x in a}
    assert len(set(trimmed.values())) == len(a)
    gap = (e-d) if d else 1
    # Uniformly safe digit loss. Smaller values than gap often work.
    budget = 0 if gap == 1 else gap
    by_divisor = defaultdict(list)
    for x in trimmed.values():
        l = lengths(x, b)
        D, h = obstruction(x, b, l)
        by_divisor[l, D, h].append(x)
    for (l, D, h), xs in by_divisor.items():
        low = max(0, h-budget)
        assert len({x % b**low for x in xs}) == 1
        assert len(xs) * 2**h <= 2**(l+budget)
    buckets = defaultdict(list)
    for f, g in collisions:
        x, u, v, w = sorted((trimmed[i] for i in f+g), reverse=True)
        assert x > u >= v > w and x*w == u*v
        l = lengths(x, b)
        assert all(y % b for y in (x, u, v, w))
        if x//gcd(x, v) < x//gcd(x, u):
            u, v = v, u
        a0 = gcd(x, u)
        p, q = x//a0, u//a0
        assert p*p < b**l and v % p == 0 and w == q*(v//p)
        sigma, tau = sign_of(u, x, b), sign_of(v, x, b)
        s = order(q-sigma*p, b)
        buckets[x, p, sigma, tau, s].append((u, v, w, q))
    validate(buckets, b, d, gap, stats)
    return len(collisions), maximum


def validate(buckets, b, d, gap, stats):
    stats['buckets'] += len(buckets)
    for (x, p, sigma, tau, s), rows in buckets.items():
        l, n = lengths(x, b), lengths(p, b)
        m = l+1-n
        D, h = obstruction(x, b, l)
        stats['nonunit rows'] += len(rows) if h else 0
        assert s <= n <= m
        assert all((u-sigma*x) % b**s == 0 for u, v, w, q in rows)
        for i in range(n):
            steps = defaultdict(set)
            wmap = {}
            for u, v, w, q in rows:
                prefix = (u % b**i, v % b**i)
                uu, vv, ww = (y // b**i % b for y in (u, v, w))
                steps[prefix].add((uu, vv))
                # Divide out the digit gap before taking residues.
                intercept = ((ww-d)//gap
                             - tau*((uu-d)//gap)
                             - sigma*((vv-d)//gap)) % b
                state = (w % b**i, intercept)
                assert wmap.setdefault(prefix, state) == state
            for choices in steps.values():
                assert len(choices) <= (2 if i < s else 3)
                stats['three-child nodes'] += len(choices) == 3
        groups = defaultdict(lambda: defaultdict(list))
        for r in rows:
            u, v, w, q = r
            groups[u % b**n, v % b**n][q].append(r)
        assert len(groups) <= 2**s * 3**(n-s)
        for tail in groups.values():
            assert len(tail) <= 2**h
            assert len({v[0][0] % b**min(l, n+h) for v in tail.values()}) == len(tail)
            stats['ambiguous q prefixes'] += len(tail) > 1
            for row in tail.values():
                delay_tree(row, b, n, m, l, sigma, s, stats)
        # Exact squared form of the real bound, including the delay saving.
        assert len(rows)**2 * 27**s <= 4**h * 3**(l+1) * 16**s


def fixtures():
    # The unique exceptional alphabet admits the same pattern at all
    # positive multiples of length eight. Check the first twelve repeats.
    ternary = ("11121121", "12212222", "21111211")
    assert tuple(int(s, 3) for s in ternary) == (3364, 4292, 5476)
    for repeats in range(1,13):
        z,y,x = (int(s*repeats, 3) for s in ternary)
        assert z < y < x and x*z == y*y
        assert (x-y)*z == (y-z)*y
        assert all(lengths(w,3) == 8*repeats for w in (x,y,z))
    # Verify a finite slice of the earlier ratio obstruction.
    for k in range(16, 19):
        A = set(words(4,2,3,k))
        match = [(x,x*49//61) for x in A if x%61==0 and x*49//61 in A]
        assert len(match)*2**(k-16) >= 5*3**(k-16)
        assert len({v for pair in match for v in pair}) == 2*len(match)
    del A
    print('fixtures: 12 ternary square collisions and base-four obstruction k=16..18')
    # A saturated common prefix. Build small trimmed words algebraically,
    # then pad on the right to verify the original length-13 collision too.
    p, a = 257, 65537
    x = p*a
    alphabet = set(words(4, 0, 1, 13))
    rows = []
    for q in (5, 21):
        for c in (1, 17):
            u, v, w = q*a, p*c, q*c
            X, U, V, W = (y*4**(13-lengths(y, 4)) for y in (x, u, v, w))
            assert {X, U, V} <= alphabet and X*W == U*V
            if (q, c) == (21, 17):
                assert W not in alphabet and w//16 % 4 == 2
                continue
            assert W in alphabet and gcd(p, q) == 1
            assert sign_of(u, x, 4) == sign_of(v, x, 4) == 1
            assert order(q-p, 4) == 1 and p <= x//gcd(x, v)
            rows.append((u, v, w, q))
    stats = Counter()
    validate({(x,p,1,1,1):rows}, 4, 0, 1, stats)
    assert stats['three-child nodes'] == 1
    # The unadjusted q-prefix argument genuinely fails for composite bases.
    # This tests the U-only assertion, without assuming the existence of V,W.
    x, p, a = 992205, 85, 11673
    assert x == p*a and p*p < 6**8
    u, u2 = a*29, a*77
    assert {x,u,u2} <= set(words(6,1,3,8))
    assert gcd(p,29) == gcd(p,77) == 1
    assert sign_of(u, x, 6) == sign_of(u2, x, 6) == -1
    assert order(29+p,6) == order(77+p,6) == 1
    assert obstruction(x, 6, 8) == (9,2) and lengths(p,6) == 3
    assert u % 6**3 == u2 % 6**3 and u % 6**5 != u2 % 6**5
    print('fixtures: 3 children attained, extra precision needed for U in base 6')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--extended', action='store_true',
                        help='check bases 3..12 and lengths 1..8, plus extra cases')
    args = parser.parse_args()
    stop_b, stop_k = (12, 8) if args.extended else (7, 6)
    fixtures()
    stats = Counter()
    for b in range(3, stop_b+1):
        for d, e in combinations(range(b), 2):
            for k in range(1, stop_k+1):
                audit(b, d, e, k, stats)
    print(f'grid b=3..{stop_b}, k=1..{stop_k}, all two-digit alphabets')
    print(dict(sorted(stats.items())))
    extra = Counter()
    for b, d, e, k in [(3, 0, 1, 8), (3, 1, 2, 8), (4, 2, 3, 7),
                       (4, 2, 3, 10), (6, 2, 3, 8)]:
        c, mx = audit(b, d, e, k, extra)
        print(f'b={b}, digits={d},{e}, k={k}: C={c}, max r={mx}')
        if (b, d, e) == (4, 2, 3):
            assert (c, mx) == {7:(1, 2), 10:(19, 2)}[k]
    print('checks passed')


if __name__ == '__main__':
    main()
