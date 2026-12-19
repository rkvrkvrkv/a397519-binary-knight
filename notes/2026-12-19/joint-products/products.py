"""Small exact checks for unordered multiplicative collisions in digit sets.
The direct comparison counts products without assuming a small ratio lemma.
"""
import argparse
import json
import math
from collections import Counter, defaultdict
from itertools import combinations, combinations_with_replacement, product
from sys import exit


def direct(words):
    first, repeated = {}, {}
    for pair in combinations_with_replacement(words, 2):
        z = pair[0] * pair[1]
        if z in first:
            repeated.setdefault(z, [first[z]]).append(pair)
        else:
            first[z] = pair
    collisions = {(a, b) for pairs in repeated.values() for a, b in combinations(pairs, 2)}
    sizes = {z: len(pairs) for z, pairs in repeated.items()}
    return len(first), sizes, collisions


def ratios(words, cutoff):
    buckets = defaultdict(list)
    for y, x in combinations(words, 2):
        g = math.gcd(x, y)
        p, q = x // g, y // g
        if p*p < cutoff:
            buckets[p, q].append((y, x))
    witnesses = defaultdict(list)
    for ratio, pairs in buckets.items():
        for (u, x), (v, y) in combinations(pairs, 2):
            left, right = tuple(sorted((u, y))), tuple(sorted((x, v)))
            if left == right or u*y != x*v:
                raise ArithmeticError("Invalid cross-pair")
            witnesses[tuple(sorted((left, right)))].append(ratio)
    return witnesses


def strip(n, b):
    exponent = 0
    while n % b == 0:
        n //= b
        exponent += 1
    return n, exponent


def digit_bits(n, b, d, e, k):
    bits = []
    for _ in range(k):
        n, t = divmod(n, b)
        if t not in (d, e):
            raise ArithmeticError("Digit outside alphabet after stripping")
        bits.append(int(t == e))
    if n:
        raise ArithmeticError("Digit string too long")
    return tuple(bits)


def audit_branching(b, d, e, k, words):
    """Finite audit of the arithmetic, injection and counting lemmas, §§2–5."""
    ratios = defaultdict(list)
    for y, x in combinations(words, 2):
        a = math.gcd(y, x)
        ratios[x//a, y//a].append(a)
    totals = dict(ratios_checked=0, solutions=0, comparisons=0, splits=0,
                  stripped_ratios=0, denominator_checks=0)
    prefixes = {}
    fib = [0, 1]
    for _ in range(k+1):
        fib.append(fib[-1]+fib[-2])
    for (p,q), scales in ratios.items():
        if len(scales) < 2:
            continue
        def need(claim, stage):
            if not claim:
                raise ArithmeticError(f"{stage} failed at {(b,d,e,k,p,q)}")
        totals["ratios_checked"] += 1
        totals["solutions"] += len(scales)
        P, alpha = strip(p, b)
        Q, beta = strip(q, b)
        totals["stripped_ratios"] += bool(alpha or beta)
        need(min(alpha,beta) == 0 and P != Q and math.gcd(P*Q,b) == 1, "unit cores")
        sign = 1 if (P-Q) % b == 0 else -1
        _, s = strip(abs(P-sign*Q), b)
        t = 0
        while b**(t+1) <= p:
            t += 1
        m = k-t
        need(1 <= s <= t+1 and m >= 1, "delay")
        rows = []
        for a in scales:
            u, v = [digit_bits(a*z,b,d,e,k) for z in (P,Q)]
            w = tuple(r-sign*z for r,z in zip(u,v))
            rows.append((v,w))
            if p*p < b**k:
                width = t+2-s
                need(1 <= width <= k, "prefix width")
                prefix = (a*q)//b**(k-width)
                key = (a*p,p,beta,sign,s,prefix)
                need(prefixes.setdefault(key,q) == q, "denominator injection")
                totals["denominator_checks"] += 1
        for (v,w), (vv,ww) in combinations(rows,2):
            i = next((j for j in range(k) if v[j] != vv[j]), k)
            h = next((j for j in range(k) if w[j] != ww[j]), k)
            need(i+s == h < k, "first disagreement")
            totals["comparisons"] += 1
        labels = [[0]*k for _ in rows]
        for i in range(k):
            by = defaultdict(lambda: [[], []])
            for j,(v,_) in enumerate(rows):
                by[v[:i]][v[i]].append(j)
            for children in by.values():
                if not all(children):
                    continue
                need(i+s < k, "split beyond end")
                forced = [child for child in children if len(
                    {rows[j][0][i+s] for j in child}) == 1]
                need(bool(forced), "forced later digit")
                for j in forced[0]:
                    labels[j][i] = 1
                totals["splits"] += 1
        need(all(not any(a and c for a,c in zip(line,line[s:])) and not any(line[-s:])
                 for line in labels), "forbidden label pair")
        need(len(set(tuple(line[:m]) for line in labels)) == len(scales), "injection")
        chains = [len(range(i,m,s)) for i in range(min(m,s))]
        need(len(scales) <= math.prod(fib[t+2] for t in chains), "chain product")
        need(len(scales) <= fib[k+1], "uniform bound")
    return totals


def check(b, d, e, k, branches=False):
    if not (b >= 3 and 0 <= d < e < b and 1 <= k <= 10):
        raise ValueError("Require b >= 3, 0 <= d < e < b, 1 <= k <= 10")
    words = sorted(sum(t*b**i for i, t in enumerate(ds))
                   for ds in product([d, e], repeat=k) if ds[-1])
    other = [t for t in (d, e) if t]
    for _ in range(k-1):
        other = [b*z+t for z in other for t in (d, e)]
    if words != other or len(set(words)) != 2**(k-(d == 0)):
        raise ArithmeticError("Digit-set mismatch")
    n = len(words)
    distinct, sizes, collisions = direct(words)
    found = ratios(other, b**k)
    if found.keys() != collisions:
        raise ArithmeticError(f"Different collision sets: {min(found.keys() ^ collisions)}")
    if any(len(rs) > 2 or (len(rs) > 1 and (a == b1 or c == d1))
           for ((a, b1), (c, d1)), rs in found.items()):
        raise ArithmeticError("Unexpected multiplicity of a ratio witness")
    pairs = n*(n+1)//2
    loss = pairs - distinct
    ambiguous = sum(sizes.values())
    if not (loss == ambiguous-len(sizes) and
            len(collisions) == sum(m*(m-1)//2 for m in sizes.values()) and
            0 <= loss <= len(collisions) and ambiguous <= 2*len(collisions)):
        raise ArithmeticError("Count identity failed")
    squares = sum(a == u or c == v for ((a, u), (c, v)) in collisions)
    result = dict(base=b, digits=[d,e], k=k, words=n, unordered_pairs=pairs,
                distinct_products=distinct, loss=loss, collisions=len(collisions),
                square_collisions=squares,
                ambiguous_pairs=ambiguous, max_multiplicity=max(sizes.values(), default=1),
                small_ratio_witnesses=sum(map(len, found.values())),
                first_collision=min(collisions, default=None))
    if branches:
        result.update(audit_branching(b,d,e,k,words))
        if result["comparisons"] != 2 * len(collisions) - squares:
            raise ArithmeticError("All-ratio pair count disagrees with square correction")
    return result


def grid(branches=True):
    """Check all 2,280 small alphabet/length triples from the research note."""
    total = Counter()
    for b in range(3,13):
        for d,e in combinations(range(b),2):
            for k in range(1,9):
                t = check(b,d,e,k,branches=branches)
                total["cases"] += 1
                for field in ("unordered_pairs","loss","collisions","square_collisions","small_ratio_witnesses",
                              "ratios_checked","solutions","comparisons","splits",
                              "stripped_ratios","denominator_checks"):
                    if field in t:
                        total[field] += t[field]
    return dict(total)


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("b", "d", "e", "k"):
        parser.add_argument(name, type=int, nargs="?")
    parser.add_argument("--grid", action="store_true", help="Bases 3–12, every digit pair, lengths 1–8")
    parser.add_argument("--branches", action="store_true", help="Audit arithmetic and finite encoding")
    args = parser.parse_args()
    try:
        single = [args.b, args.d, args.e, args.k]
        if args.grid and all(z is None for z in single):
            result = grid(branches=args.branches)
        elif not args.grid and all(z is not None for z in single):
            result = check(*single, branches=args.branches)
        else:
            parser.error("Choose either b d e k or --grid")
        print(json.dumps(result, indent=2))
    except (ValueError, ArithmeticError) as exc:
        exit(f"Check failed: {exc}")
