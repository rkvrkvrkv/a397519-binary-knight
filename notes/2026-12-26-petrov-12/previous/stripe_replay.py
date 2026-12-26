"""Independent final-step check. Python 3.10+, no dependencies.
Each input line is a root from the optional dump of stripes.cpp.
This checks just the final marked-stripe obstruction, not prefix enumeration.
"""
from collections import Counter
from functools import lru_cache
from itertools import combinations, product
from pathlib import Path
import sys


def require(ok):
    if not ok:
        raise ValueError("invalid root or unsuccessful transport check")


class Game:
    def __init__(self, d, r):
        self.d, self.r = d, r
        self.A = tuple(range(d))
        self.B = tuple(range(d, 12))
        self.bit = [1 << (11 - j) for j in range(12)]
        self.ab = {cell: 1 << (4 * t) for t, cell in enumerate(product(self.A, self.B))}
        self.total = sum(self.ab.values())
        self.limit = r * self.total
        self.pairs = []
        for a, b in combinations(range(12), 2):
            fixed = sum(v for p, v in self.ab.items() if a not in p and b not in p)
            self.pairs.append((self.bit[a], self.bit[b], self.ab.get((a, b), 0), fixed))

    @lru_cache(None)
    def masks(self, row):
        missing = [a for a in self.A if not row & self.bit[a]]
        occupied = [b for b in self.B if row & self.bit[b]]
        marked = set()
        for I in combinations(missing, self.r):
            marked.add(sum(self.ab[a, b] for a in I for b in occupied))
        for J in combinations(occupied, self.r):
            marked.add(sum(self.ab[a, b] for a in missing for b in J))
        return tuple(sorted(marked))

    def assignments(self, domains):
        """Exact vector sum by ordinary 4-bit packed components.
        At each recursion each cell has between 0 and r missing marks.
        """
        order = sorted(range(len(domains)), key=lambda i: len(domains[i]))
        masks = [0] * len(domains)
        sentinel = 8 * self.total

        def visit(depth, todo):
            if depth == len(order):
                if todo == 0:
                    yield tuple(masks)
                return
            i = order[depth]
            for option in domains[i]:
                residual = todo - option
                # The first underflow in base 16 produces a digit 15.
                if residual & sentinel:
                    continue
                masks[i] = option
                yield from visit(depth + 1, residual)

        yield from visit(0, self.limit)

    def legal_step(self, rows, stripes, a, b, fixed, x, y):
        domains = []
        for i, row in enumerate(rows):
            q = row ^ (a | b) if i in (x, y) else row
            domain = [z for z in self.masks(q) if (z ^ stripes[i]) & fixed == 0]
            if not domain:
                return False
            domains.append(domain)
        return next(self.assignments(domains), None) is not None

    def possible(self, rows, stripes):
        for a, b, cell, fixed in self.pairs:
            left = [i for i, row in enumerate(rows) if row & (a | b) == a]
            right = [i for i, row in enumerate(rows)
                     if row & (a | b) == b and not stripes[i] & cell]
            require(len(left) == len(right))
            # Hall's criterion for the graph of earlier partners.
            adj = []
            for y in right:
                neighbors = {x for x in left if x < y and
                             self.legal_step(rows, stripes, a, b, fixed, x, y)}
                if not neighbors:
                    return False
                adj.append(neighbors)
            for k in range(2, len(adj) + 1):
                if any(len(set.union(*subset)) < k for subset in combinations(adj, k)):
                    return False
        return True

    def verify(self, full):
        require(len(full) == 12 and full == sorted(full, reverse=True))
        require(all(0 <= v < 4096 and v.bit_count() == self.d for v in full))
        require(all(sum(bool(v & b) for v in full) == self.d for b in self.bit))
        require(full[0] == sum(self.bit[:self.d]))
        require((full[0] & ~full[self.r]).bit_count() == self.r)
        rows = full[self.r:]
        count = 0
        for stripes in self.assignments([self.masks(v) for v in rows]):
            count += 1
            require(not self.possible(rows, stripes))
        require(count > 0)
        return count


def check(name):
    games = {}
    stats = Counter()
    seen = set()
    with Path(name).open(encoding="ascii") as source:
        for line in source:
            full = list(map(int, line.split()))
            require(len(full) == 12 and tuple(full) not in seen)
            seen.add(tuple(full))
            key = d, r = full[0].bit_count(), full.count(full[0])
            require(d in (5, 6) and 2 <= r <= d - 2)
            if key not in games:
                games[key] = Game(d, r)
            stats["roots", d, r] += 1
            stats["assignments", d, r] += games[key].verify(full)
    require(bool(seen))
    for d, r in sorted(games):
        print(f"d={d} r={r} roots={stats['roots',d,r]} "
              f"balanced_markings={stats['assignments',d,r]} survivors=0")


if __name__ == "__main__":
    require(len(sys.argv) > 1)
    for filename in sys.argv[1:]:
        check(filename)
