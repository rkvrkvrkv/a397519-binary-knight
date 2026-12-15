"""Small independent checks for Product collisions in a two-digit Cantor set.

Python 3.10+ only. All arithmetic testing the two bounds is integral.
The Lean theorem handles every k >= 16 for the loss lower bound.
"""
from collections import defaultdict
from math import gcd
from pathlib import Path
import csv


states = [-5, -4, 0, 5, 8, 9, 11, 12, 15, 20, 24, 25]
weights = [3, 12, 5, 2, 16, 8, 8, 16, 2, 5, 12, 3]
at16 = [8, 28, 10, 6, 31, 17, 10, 23, 2, 8, 14, 4]
weights = dict(zip(states, weights))


def edges():
    # Build edges directly from the digit equation. States outside the
    # table are discarded intentionally. A subgraph suffices.
    incoming = {t: [] for t in states}
    for s in states:
        for a in (2, 3):
            for b in (2, 3):
                t = 4*s+49*a-61*b
                if t in incoming:
                    incoming[t].append((s, a, b))
    return incoming


def apply(v):
    return {t: sum(v[s] for s, a, b in row) for t, row in incoming.items()}


def alphabet(k):
    return [(4**k-1) - sum(((i >> j) & 1)*4**j for j in range(k))
            for i in range(2**k)]


def certificate():
    assert sum(map(len, incoming.values())) == 16
    for t, row in incoming.items():
        assert len(row) == len({a for s, a, b in row})
        assert 2*apply(weights)[t] >= 3*weights[t]
    w = {t: int(t == 0) for t in states}
    with (Path(__file__).parent.parent/'products.csv').open() as source:
        table = {int(row['k']): int(row['loss']) for row in csv.DictReader(source)}
    for k in range(1, 101):
        w = apply(w)
        if k <= 16:
            A = set(alphabet(k))
            pairs = [(x, 49*x//61) for x in A if 49*x % 61 == 0 and 49*x//61 in A]
            # Brute force membership above is independent of the graph.
            assert len(pairs) == w[0]
            assert all(x > v for x, y in pairs for u, v in pairs)
            seen = set()
            for i, (x, y) in enumerate(pairs):
                for u, v in pairs[:i]:
                    assert x*v == u*y and (x, v) != (u, y)
                    assert (x, v) not in seen and (u, y) not in seen
                    seen.update(((x, v), (u, y)))
            assert len(seen) == w[0]*(w[0]-1)
            assert len(seen)//2 <= table[k]
            print(f"k={k:2}  paths={w[0]:2}  disjoint equalities={len(seen)//2:2}  total loss={table[k]}")
        if k == 16:
            assert list(w.values()) == at16
        if k >= 16:
            r = k-16
            assert all(w[t]*2**r >= weights[t]*3**r for t in states)
            assert 4**r*(w[0]//2)**2 >= 4*9**r
    print("All 16 transitions and the integer certificate passed.")


def upper(k):
    # Test the two weighted bounds for every ratio > 1 realized at k.
    # No graph generation or pruning is used here.
    A = alphabet(k)
    group = defaultdict(lambda: [0, 0, 0])
    for i, x in enumerate(A):
        for y in A[i+1:]:
            g = gcd(x, y)
            h = (x ^ y).bit_count()  # 2 and 3 differ in exactly one bit
            row = group[x//g, y//g]
            row[0] += 1
            row[1] += 2**h
            row[2] += 8**(k-h)
    for count, first, second in group.values():
        assert first <= 2**k and second <= 10**k
        assert count**4 <= 10**k
    print(f"k={k:2}  ratios={len(group)}  largest class={max(r[0] for r in group.values())}")


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Enable assertions by running Python without -O.")
    incoming = edges()
    certificate()
    for k in range(1, 10):
        upper(k)
