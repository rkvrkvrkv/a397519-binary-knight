#!/usr/bin/env python3
"""The five-active-answer, eight-live-label calculation.

    python3 eight.py                   # verify all the supplied certificates
    python3 eight.py --emit DIRECTORY  # export DIMACS instances
    python3 eight.py --collect DIRECTORY > newproof.txt
    python3 eight.py --proof newproof.txt

The optional --collect step expects an individual proof mNN.cnf.trace for
every exported mNN.cnf. A proof consists of RUP additions with explicit hints.
See verify() for the precise syntax of a proof line.
Only the standard library of Python 3 is used.
"""
import argparse
from itertools import combinations, permutations, product
from pathlib import Path

S = (1, 2, 4, 8, 16)
L = tuple(range(8))


def subset(A):
    return [p for p in S if p & A]


def antichain(family):
    return all(x & ~y and y & ~x for x, y in combinations(family, 2))


def families():
    """Choose a singleton coordinate 16, then forget the coordinate.
    A permutation of answers and a permutation of labels preserve all tests.
    """
    sides = [C for C in combinations(range(1, 15), 4) if antichain(C)]
    assert len(sides) == 25
    tables = [[sum(y for x, y in zip(S, order) if x & m) for m in range(32)]
              for order in permutations(S)]
    out = set()
    for P, N in product(sides, repeat=2):
        M = tuple(m | 16 for m in P) + N
        key = min(tuple(sorted(f[m] for m in M)) for f in tables)
        out.add(key)
    return sorted(out)


def split(M, p):
    halves = [[m for m in M if bool(m & p) == positive] for positive in (0, 1)]
    return all(len(half) == 4 and antichain(half) for half in halves)


def candidate(M, A, B, for_cut=True):
    """Tests with masks alone for a prospective cut {A,B}."""
    if A & B or (for_cut and A in S and B in S):
        return False
    for X, U in ((A, B), (B, A)):
        if for_cut and X in S and not split(M, X):
            return False
        for p in subset(X):
            if not any(U & ~m == 0 and not p & m for m in M):
                return False
        if not for_cut:
            G = [m for m in M if m & X and U & ~m]
            if len(G) <= 5 and not any(antichain(g) for g in combinations(G, 3)):
                return False
    # Three arrows for sharp pairs, four for cuts. The two sets may overlap.
    E = [(m, n) for m in L for n in L
         if A & M[m] & ~M[n] and B & M[n] & ~M[m]]

    def match(left, first, used):
        if not left:
            return True
        return any(match(left - 1, m + 1, used | {n}) for m, n in E
                   if m >= first and n not in used)

    return match(4 if for_cut else 3, 0, set())


class Formula:
    def __init__(self):
        self.n = 0
        self.clauses = []

    def var(self):
        self.n += 1
        return self.n

    def add(self, *clause):
        self.clauses.append(tuple(dict.fromkeys(clause)))

    def dimacs(self, path):
        with path.open('w') as stream:
            print('p cnf', self.n, len(self.clauses), file=stream)
            for C in self.clauses:
                print(*C, 0, file=stream)


def encode(M, cuts):
    F = Formula()
    var, add = F.var, F.add
    columns = range(2)  # 0 = Y, 1 = W
    W = [{c: var() for c in cuts} for s in columns]
    # At least one singleton cut. Choose the name Y for a witnessing column.
    add(*(w for (a, b), w in W[0].items() if a in S or b in S))

    # SH includes all sharp pairs, also those not giving cuts.
    sharp = [(a, b) for a, b in combinations(range(1, 32), 2)
             if candidate(M, a, b, for_cut=False)]
    SH = [{k: var() for k in sharp} for s in columns]
    for s in columns:
        for (a, b), w in W[s].items():
            if (a, b) in SH[s]:
                add(-w, SH[s][a, b])
            else:
                add(-w)
    # G is the sharp graph on the five answers.
    G = {}
    for p, q in combinations(S, 2):
        edge = G[p, q] = G[q, p] = var()
        for s in columns:
            uses = [w for (a, b), w in W[s].items()
                    if (p & a and q & b) or (q & a and p & b)]
            for (A, U), w in SH[s].items():
                if (p & A and q & U) or (q & A and p & U):
                    add(-w, edge)
            for w in uses:
                add(-w, edge)
            add(-edge, *uses)
    for p in S:
        add(*(G[p, q] for q in S if q != p))
    omit = {p: var() for p in S}
    add(*omit.values())
    for p in S:
        for q, r in combinations([q for q in S if q != p], 2):
            add(-omit[p], G[q, r])

    # H[m,p,q] says that p-q has width one and is maximal at live label m.
    H = {}
    for m in L:
        for p in subset(M[m]):
            for q in subset(~M[m]):
                H[m, p, q] = var()
                add(-H[m, p, q], G[p, q])
            add(*(H[m, p, q] for q in subset(~M[m])))

    # B[m,n,p,q] records the positive diagonal for labels m,n in ZH.
    B = {}
    R = {}
    for m, n in combinations(L, 2):
        X, U = subset(M[m] & ~M[n]), subset(M[n] & ~M[m])
        block = {}
        for p, q in product(X, U):
            b = block[p, q] = B[m, n, p, q] = var()
            u, v = H[m, p, q], H[n, q, p]
            add(-b, u)
            add(-b, v)
            add(-u, -v, b)
        # The positive diagonals of a sharp pair form a rectangle.
        for (p, q), (a, b) in combinations(block, 2):
            add(-block[p, q], -block[a, b], block[p, b])
            add(-block[p, q], -block[a, b], block[a, q])
        R[m, n] = var()
        add(-R[m, n], *block.values())
    for s in columns:
        for (A, U), w in W[s].items():
            for p in (A, U):
                if p in S:
                    for m, n in combinations(L, 2):
                        if (M[m] & p) == (M[n] & p):
                            add(-w, R[m, n])

    matching_constraints(M, F, B, SH, W)
    # Two masks per chosen extension of a positive event in ZH.
    signs = {}
    for m in L:
        for p in subset(M[m]):
            for s in columns:
                h = signs[m, p, s] = {q: var() for q in S}
                add(-h[p])
                for q in subset(~M[m]):
                    add(-H[m, p, q], h[q])

    # A positive diagonal in ZH induces sharp pairs in Y and W.
    # These pairs need not be cuts.
    # Their high sides cannot both be {q}, nor both low sides {p}.
    for (m, n, p, q), b in B.items():
        choices = []
        for s in columns:
            h, g = signs[m, p, s], signs[n, q, s]
            use = {}
            for (A, U), w in SH[s].items():
                X, V = (A, U) if q & A else (U, A)
                if not q & X or not p & V:
                    continue
                z = use[X, V] = var()
                add(-z, b)
                add(-z, w)
                for t in subset(X):
                    add(-z, h[t])
                    add(-z, -g[t])
                for t in subset(V):
                    add(-z, -h[t])
                    add(-z, g[t])
            add(-b, *use.values())
            choices.append(use)
        for (A, U), u in choices[0].items():
            for (C, V), v in choices[1].items():
                if A == C == q or U == V == p:
                    add(-u, -v)

    linked_choices(M, F, H, SH, W)
    return F


def matching_constraints(M, F, B, SH, W):
    """Use three non-Z activations, plus the initial arrow for cuts."""
    def beta(m, n, p, q):
        return B[m, n, p, q] if m < n else B[n, m, q, p]

    def forbid_small_cover(flag, E, r):
        left = sorted(set(m for m, n in E))
        right = sorted(set(n for m, n in E))
        if len(left) < r or len(right) < r:
            F.add(-flag)
            return
        for i in range(r):
            for starts in combinations(left, i):
                for ends in combinations(right, r - 1 - i):
                    F.add(-flag, *(z for (m, n), z in E.items()
                                   if m not in starts and n not in ends))

    for s in range(2):
        for (A, D), sharp in SH[s].items():
            E = {}
            for m, n in product(L, repeat=2):
                X, Y = M[m] & ~M[n], M[n] & ~M[m]
                if not A & X or not D & Y:
                    continue
                if (A in S and X in S) or (D in S and Y in S):
                    continue
                u = E[m, n] = F.var()
                possible = []
                for p, q in product(subset(A & X), subset(D & Y)):
                    z = beta(m, n, p, q)
                    possible.append(z)
                    if A in S:
                        F.add(-u, -z, *(beta(m, n, t, q) for t in subset(X) if t != p))
                    if D in S:
                        F.add(-u, -z, *(beta(m, n, p, t) for t in subset(Y) if t != q))
                F.add(-u, *possible)
            forbid_small_cover(sharp, E, 3)
            if (A, D) in W[s]:
                forbid_small_cover(W[s][A, D], E, 4)


def linked_choices(M, F, H, SH, W):
    """One extension for each (p,U) occurring in a sharp pair.
    Its mask in the opposite column is shared by every comparison.
    """
    for s in range(2):
        K = {}
        for (a, b), w in SH[s].items():
            for A, U in ((a, b), (b, a)):
                for p in subset(A):
                    if (p, U) not in K:
                        k = F.var()
                        g = {r: F.var() for r in S}
                        K[p, U] = k, g
                        witnesses = []
                        for m in L:
                            if M[m] & p or U & ~M[m]:
                                continue
                            u = F.var()
                            witnesses.append(u)
                            F.add(-u, k)
                            for q in subset(U):
                                F.add(-u, H[m, q, p])
                        for q in subset(U):
                            F.add(-k, g[q])
                        F.add(-k, -g[p])
                        F.add(-k, *witnesses)
                        for x, y in combinations(witnesses, 2):
                            F.add(-x, -y)
                    F.add(-w, K[p, U][0])
        for ((p, U), (k, f)), ((q, V), (t, g)) in combinations(K.items(), 2):
            if not p & V or not q & U:
                continue
            choices = []
            for (a, b), w in W[1 - s].items():
                X, Y = (a, b) if a & q else (b, a)
                if not q & X or not p & Y or X & V or Y & U:
                    continue
                z = F.var()
                choices.append(z)
                F.add(-z, k)
                F.add(-z, t)
                F.add(-z, w)
                for r in subset(X):
                    F.add(-z, f[r])
                    F.add(-z, -g[r])
                for r in subset(Y):
                    F.add(-z, g[r])
                    F.add(-z, -f[r])
            F.add(-k, -t, *choices)


def cases():
    for index, M in enumerate(families(), 1):
        cuts = [(A, B) for A, B in combinations(range(1, 32), 2)
                if candidate(M, A, B)]
        if any(a in S or b in S for a, b in cuts):
            yield index, M, cuts, encode(M, cuts)


def verify(F, proof):
    """Check RUP with explicit hints. Each proof line gives
       new clause, zero, one-based indices of unit steps and conflict, zero.
    The clauses of F have indices 1 through len(F.clauses).
    """
    database = [None] + F.clauses
    count, steps = 0, 0
    for line in proof:
        data = [int(x) for x in line.split()]
        pos = data.index(0)
        if data[-1] != 0 or len(data) < pos + 3:
            raise ValueError('Malformed proof line')
        C, hints = tuple(data[:pos]), data[pos+1:-1]
        if any(not 1 <= abs(x) <= F.n for x in C):
            raise ValueError('Unknown variable')
        if len(set(map(abs, C))) != len(C):
            raise ValueError('Repeated variable')
        # Set every literal of the proposed clause to false.
        true = {-x for x in C}
        for j, index in enumerate(hints):
            if not 1 <= index < len(database):
                raise ValueError('Unavailable antecedent')
            # The literals whose negations are not yet true remain.
            left = [x for x in database[index] if -x not in true]
            if j == len(hints) - 1:
                if left:
                    raise ValueError('Missing conflict')
            elif len(left) == 1 and left[0] not in true:
                true.add(left[0])
            else:
                raise ValueError('Incorrect unit step')
        database.append(C)
        count += 1
        steps += len(hints)
        if not C:
            return count, steps
    raise ValueError('Missing empty clause')


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument('--emit', type=Path)
    mode.add_argument('--collect', type=Path)
    mode.add_argument('--proof', type=Path, default=Path(__file__).with_name('eight.trace'))
    args = parser.parse_args()
    if args.emit:
        args.emit.mkdir(exist_ok=True, parents=True)
    elif not args.collect:
        proof = iter(args.proof.read_text().splitlines())
        print('Canonical mask families', len(families()))
        print('case masks / cuts / variables / clauses / checked RUP lines / hints')
    count, total, steps = 0, 0, 0
    for i, M, cuts, F in cases():
        name = f'm{i:02d}.cnf'
        if args.emit:
            F.dimacs(args.emit / name)
        elif args.collect:
            print('c', name)
            print((args.collect / (name + '.trace')).read_text(), end='')
        else:
            if next(proof) != 'c ' + name:
                raise ValueError("Wrong proof order at " + name)
            lines, hints = verify(F, proof)
            steps += hints
            total += lines
            count += 1
            print(name, M, len(cuts), F.n, len(F.clauses), lines, hints, flush=True)
    if not args.emit and not args.collect:
        if next(proof, None) is not None:
            raise ValueError("Unused proof data")
        print('VERIFIED', count, 'unsatisfiable cases,', total, 'RUP additions,', steps, 'hints')


if __name__ == '__main__':
    main()
