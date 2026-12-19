#!/usr/bin/env python3
"""Exhaustive integer certificates for reduced ratios in a finite height range.

Run with Python 3.9+ and no dependencies. The two exceptional ratios are
checked separately. See Ratios.md for the argument and the exact scope.
"""
import argparse
from collections import Counter
from math import gcd


def require(condition, detail):
    if not condition:
        raise ArithmeticError(detail)


def transfer(p, q):
    """Incoming rows on states reachable from 0 that can return to 0."""
    lo, hi = -((3*q - 2*p)//3), (3*p - 2*q)//3
    increments = (2*(q-p), 3*(q-p), 3*q-2*p, 2*q-3*p)
    rev = {0: []}
    todo = [0]
    for s in todo:
        shift = 4*s
        for d in increments:
            t = shift + d
            if lo <= t <= hi:
                if t not in rev:
                    rev[t] = []
                    todo.append(t)
                rev[t].append(s)
    if not rev[0]:
        return [], []
    states = [0]
    index = {0: 0}
    rows = []
    for t in states:
        row = []
        for s in rev[t]:
            if s not in index:
                index[s] = len(states)
                states.append(s)
            row.append(index[s])
        rows.append(row)
    return states, rows


def certify(p, q, rows):
    """Find positive integer weights w, then verify 2Aw <= 3w directly."""
    w = [1]*len(rows)
    for rounds in range(1, 1001):
        changed = False
        for i, row in enumerate(rows):
            target = (2*sum(w[j] for j in row)+2)//3
            if w[i] < target:
                w[i] = target
                changed = True
        if not changed:
            break
    require(all(x > 0 for x in w), (p, q, w))
    for i, row in enumerate(rows):
        require(2*sum(w[j] for j in row) <= 3*w[i], (p, q, i, w))
    return max(w), rounds


def edges(p, q, states, rows):
    """Recover the digit labels on the trimmed graph and check its rows."""
    out = {s: {} for s in states}
    for i, t in enumerate(states):
        for j in rows[i]:
            s = states[j]
            labels = [(a, b) for a in (2, 3) for b in (2, 3)
                      if 4*s + q*a - p*b == t]
            require(len(labels) == 1, (p, q, s, t))
            label, = labels
            require(label not in out[s], (p, q, s, label))
            out[s][label] = t
    return out


def exceptions(graphs):
    """Check the exceptional graphs independently of the general dilation proof."""
    states, rows = graphs[61, 49]
    first = edges(61, 49, states, rows)
    # From the initial state all states can be reached in exactly 13 steps.
    paths = [int(s == 0) for s in states]
    for _ in range(13):
        paths = [sum(paths[j] for j in row) for row in rows]
    require(len(states) == 12 and min(paths) > 0, (states, paths))
    # Integer subeigenvector proving a strictly larger rate than 3/2.
    w = [1]*len(rows)
    for _ in range(50):
        w = [w[i] + sum(w[j] for j in row) for i, row in enumerate(rows)]
    for i, row in enumerate(rows):
        require(1000*sum(w[j] for j in row) >= 1506*w[i], (i, w))
    print("61/49: 12 states, lower certificate 1506/1000")
    if (4081, 3841) not in graphs:
        return
    second = edges(4081, 3841, *graphs[4081, 3841])
    # At every digit, update the front state and move it to the back.
    iso = {0: (12, 0)}
    todo = [0]
    for t in todo:
        a, b = iso[t]
        require(first[a].keys() == second[t].keys(), (t, a, b))
        for label, u in second[t].items():
            pair = (b, first[a][label])
            if u not in iso:
                iso[u] = pair
                todo.append(u)
            require(iso[u] == pair, (u, iso[u], pair))
    require(len(iso) == len(second) == 144 and
            set(iso.values()) == {(a, b) for a in first for b in first}, iso)
    print("4081/3841: 144 states, labelled interleaving isomorphism verified")


def check(limit):
    stats = Counter()
    graphs = {}
    for p in range(2, limit+1):
        for q in range(1, p):
            if gcd(p, q) != 1:
                continue
            stats['reduced ratios'] += 1
            if 2*p >= 3*q:
                stats['outside open digit interval'] += 1
                continue
            if p%2 == 0 or q%2 == 0:
                stats['even numerator or denominator'] += 1
                continue
            states, rows = transfer(p, q)
            stats['graphs tested'] += 1
            if not rows:
                stats['no positive-length return'] += 1
                continue
            if (p, q) in ((61, 49), (4081, 3841)):
                graphs[p, q] = (states, rows)
                stats['exceptional graphs'] += 1
                continue
            w, rounds = certify(p, q, rows)
            stats['positive certificates'] += 1
            stats['certified states'] += len(rows)
            stats['largest certified graph'] = max(stats['largest certified graph'], len(rows))
            stats['maximum certificate entry'] = max(stats['maximum certificate entry'], w)
            stats['maximum iterations'] = max(stats['maximum iterations'], rounds)
    require(set(graphs) == {pair for pair in ((61, 49), (4081, 3841))
                            if pair[0] <= limit}, graphs.keys())
    print(f"Reduced ratios p/q with 1 <= q < p <= {limit}")
    for label, value in stats.items():
        print(f"{label}: {value}")
    exceptions(graphs)


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--limit', type=int, default=4096,
                        help='maximum numerator, inclusive (default 4096)')
    args = parser.parse_args()
    if args.limit < 61:
        parser.error('the numerator limit must include the benchmark 61/49')
    check(args.limit)
