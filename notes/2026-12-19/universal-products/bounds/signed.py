#!/usr/bin/env python3
"""Independent exact checks for the delayed signed-digit argument.

Only the Python standard library is needed. The tested claims are finite
necessary steps in the paper. These tests are separate from the Lean proof.
"""
import argparse
from collections import Counter, defaultdict
from fractions import Fraction
from itertools import combinations, combinations_with_replacement, product
from math import gcd


def require(cond, detail):
    if not cond:
        raise ArithmeticError(detail)


def bit_table(b, lam, mu):
    by_z = defaultdict(Counter)
    for x, u, v, w in product((0, 1), repeat=4):
        z = w - u - v + x
        derivative = (lam * (u - x) + mu * (v - x)) % b
        by_z[z % b][abs(z), derivative] += 1
    return by_z


def le_root(a, c, r):
    """Sign test for a + c*sqrt(r) <= 0 by integer squaring."""
    if c == 0:
        return a <= 0
    if c > 0:
        return a < 0 and r*c*c <= a*a
    return a <= 0 or a*a <= r*c*c


def action(b, lam, mu, counts, saved):
    # All unmarked extensions must have the same derivative. Letting
    # every edge with that derivative go unmarked is the worst case.
    # saved=None checks terminal weights, with no marks in any class.
    if b == 3:
        # gamma=3+sqrt(7). Represent 18*y^(-k) by (a,c) for a+c*sqrt(7)
        # using y=(sqrt(7)-1)/2 in the single-derivative case.
        r = 7
        a, c = (-18*3, -18) if saved is not None else (-18*8, 0)
        weights = {-1: (-9, 9), 0: (18, 0), 1: (6, 6), 2: (16, 4)}
        if lam and mu:
            weights = {k: (18*Fraction(10,9)**k, 0) for k in weights}
    else:
        # gamma=2*phi^2. Represent 2*phi^k by (a,c) for a+c*sqrt(5).
        r = 5
        a, c = (-6, -2) if saved is not None else (-2*8, 0)
        weights = {-1: (-1, 1), 0: (2, 0), 1: (1, 1), 2: (3, 1)}
    for (k, f), n in counts.items():
        da, dc = weights[k-int(saved is not None and f != saved)]
        a += n*da
        c += n*dc
    require(le_root(a, c, r), (b, lam, mu, counts, saved, a, c, r))


def centered(z, carry, b):
    # The representative interval is [ -floor((b-1)/2), floor(b/2) ].
    t = z + carry
    a = (b-1)//2
    r = (t + a) % b - a
    return r, (t - r)//b


def local_checks(limit):
    coeffs, actions, transitions = 0, 0, 0
    for b in range(3, limit+1):
        for z, carry in product(range(-2, 3), range(-1, 2)):
            r, nxt = centered(z, carry, b)
            # Telescoping cost. A newly created carry needs a heavy digit.
            require(abs(nxt) <= 1 and int(r != 0) + abs(nxt) <= abs(z) + abs(carry),
                    (z, carry, b, r, nxt))
            transitions += 1
        for lam, mu in product(range(b), repeat=2):
            if lam == mu == 0:
                continue
            coeffs += 1
            by_z = bit_table(b, lam, mu)
            for counts in by_z.values():
                for saved in {None} | {f for k, f in counts}:
                    action(b, lam, mu, counts, saved)
                    actions += 1
    print(f"b=3..{limit} all local tests: {coeffs} coefficient pairs, "
          f"{actions} weighted branches, {transitions} carry transitions")


def alphabet(b, d, e, k):
    # Enumeration of clean words directly, also allowing a short leading
    # part of zeros when the original alphabet contains zero.
    a = [z for z in (d, e) if z != 0]
    for i in range(1, k):
        a = [x+y*b**i for y in (d,e) for x in a]
    return a


def equalities(a):
    # No ratio cutoff, residue restrictions or shift assumptions.
    old, many = {}, {}
    for pair in combinations_with_replacement(a, 2):
        value = pair[0]*pair[1]
        if value in old:
            many.setdefault(value, [old[value]]).append(pair)
        else:
            old[value] = pair
    for ways in many.values():
        for pair1, pair2 in combinations(ways, 2):
            x,u,v,w = sorted(pair1 + pair2, reverse=True)
            require(x*w == u*v and x>u>=v>w, (x,u,v,w))
            yield (x,u,v,w)
            if u != v:
                yield (x,v,u,w)


def sign_delay(y, x, b):
    a = gcd(x,y)
    p,q = x//a, y//a
    require(gcd(p*q,b)==1, (p,q,b))
    sign = 1 if (q-p)%b==0 else -1
    delta = sign*q - p
    require(delta != 0 and delta%b==0, (x,y,p,q,b))
    t = 0
    while delta%b==0:
        delta //= b
        t += 1
    return sign, t, delta*pow(p,-1,b)%b


def signed_digits(b,d,e,k,row):
    x,u,v,w = row
    sigma, s, a = sign_delay(u,x,b)
    tau, t, c = sign_delay(v,x,b)
    m = min(s,t)
    lam,mu = c if t == m else 0, a if s == m else 0
    transformed = []
    carry = 0
    for i in range(k):
        bits = []
        for number, sign in zip(row, (sigma*tau,tau,sigma,1)):
            digit = number//b**i % b
            require(digit in (d,e), (row,i,d,e,b))
            bits.append(int((digit==e) == (sign==1)))
        X,U,V,W = bits
        z = X-U-V+W
        derivative = (lam*(U-X)+mu*(V-X))%b
        r,carry = centered(z,carry,b)
        transformed.append((z,derivative,r,carry))
    return (sigma,tau,m,lam,mu), transformed


def check_rows(b,d,e,k,rectangles,stats):
    # Weakest grouping. Neither X nor p nor either individual delay is
    # assumed fixed when checking the slope at a four-word prefix.
    nodes = {}
    for row in rectangles:
        key, digits = signed_digits(b,d,e,k,row)
        _,_,m,lam,mu = key
        stats['ordered middle choices'] += 1
        stats['nontrivial digit-gap gcd'] += gcd(e-d,b)>1
        stats['nonunit top'] += gcd(row[0],b)>1
        stats['one nonzero derivative'] += not (lam and mu)
        stats['two nonzero derivatives'] += bool(lam and mu)
        stats['negative ratio sign'] += min(key[0],key[1]) < 0
        stats['carry'] += sum(bool(r[3]) for r in digits)
        for i,(z,derivative,r,carry) in enumerate(digits):
            n = b**i
            prefix = tuple(x%n for x in row)
            delay = i+m
            j = min(k,delay)
            # The entire lower signed prefix is fixed modulo b^j.
            low = sum(digits[l][0] * b**l for l in range(j)) % b**j
            intercept = (digits[delay][2]-derivative)%b if delay<k else None
            value = (z%b,low,intercept)
            seen = nodes.setdefault((key,i,prefix),value)
            require(value==seen, (b,d,e,k,row,key,i,prefix,value,seen))
            stats['steps'] += 1
            if delay < k:
                stats['tested delayed steps'] += 1
    return len(nodes)


def exhaustive(extended):
    stats = Counter()
    for b in range(3,13):
        for d,e in combinations(range(b),2):
            last = 8 if not extended else (11 if b == 3 else 10 if b<=6 else 9)
            for k in range(1,last+1):
                a = alphabet(b,d,e,k)
                stats['alphabets and lengths'] += 1
                stats['products'] += len(a)*(len(a)+1)//2
                n = check_rows(b,d,e,k,equalities(a),stats)
                stats['nodes'] += n
    stats['nontrivial node comparisons'] = stats['steps'] - stats['nodes']
    for label in sorted(stats):
        print(f"{label}: {stats[label]}")
    for label in ('negative ratio sign','one nonzero derivative','two nonzero derivatives',
                  'carry','nonunit top','nontrivial digit-gap gcd','nontrivial node comparisons'):
        require(stats[label]>0, ('fixture missing',label))


if __name__ == '__main__':
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--extended',action='store_true',help='Larger tables, uses extra RAM')
    args = parser.parse_args()
    local_checks(48 if args.extended else 24)
    exhaustive(args.extended)
