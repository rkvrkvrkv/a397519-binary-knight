"""Reproduce the finite checks in Orbit-Overlap.pdf (Python 3.10+).

Use only the Python standard library. The channel is memoryless with an
independent flip probability 0 < p < 1/2. Under maximum likelihood, winners
are precisely the closest words. For a transmitted word x and distance d,
sum the tie shares over all outputs y at distance d from x. Multiplication
by p**d * (1-p)**(n-d) and summation over d gives conditional success.
The share counts are scaled by lcm(1,...,16) to keep them integral.

We compare all coefficients for all x in O contained in U. This checks
the per-word step, not the general asymptotic theorem or its premise.
"""
from collections import Counter
from fractions import Fraction
from itertools import combinations, permutations
from math import lcm


def permute(word, perm):
    return sum(((word >> i) & 1) << j for i, j in enumerate(perm))


def all_subgroups(perms):
    """Grow each subgroup by one permutation, starting with the identity."""
    index = {p: i for i, p in enumerate(perms)}
    mult = [[index[tuple(p[k] for k in q)] for q in perms] for p in perms]

    def generated_by(generators):
        found, queue = {0}, [0]
        while queue:
            i = queue.pop()
            for j in generators:
                k = mult[i][j]
                if k not in found:
                    found.add(k)
                    queue.append(k)
        return frozenset(found)

    trivial = frozenset([0])
    all_groups, queue = {trivial}, [trivial]
    while queue:
        group = queue.pop()
        for i in set(range(len(perms))) - group:
            larger = generated_by(group | {i})
            if larger not in all_groups:
                queue.append(larger)
                all_groups.add(larger)
    return all_groups


def mask(code):
    return sum(1 << x for x in code)


def compare_all():
    n = 4
    words = range(1 << n)
    perms = list(permutations(range(n)))
    groups = all_subgroups(perms)
    orbits = {tuple(sorted({permute(x, perms[g]) for g in group}))
              for group in groups for x in words}
    by_size = Counter(map(len, orbits))
    assert len(groups) == 30
    assert by_size == {1: 16, 2: 27, 3: 16, 4: 5, 6: 1}
    scale = lcm(*range(1, len(words) + 1))
    shares = [0] + [scale // k for k in range(1, len(words) + 1)]
    index = {1 << x: x for x in words}
    shells = [[mask(x for x in words if (x ^ y).bit_count() == d)
               for d in range(n + 1)] for y in words]

    def scores(code):
        coeff = [[0] * (n + 1) for _ in words]
        for rings in shells:
            for d, ring in enumerate(rings):
                winners = ring & code
                if winners:
                    share = shares[winners.bit_count()]
                    while winners:
                        bit = winners & -winners
                        coeff[index[bit]][d] += share
                        winners ^= bit
                    break
        return coeff

    bounds = []
    for orbit in orbits:
        values = scores(mask(orbit))
        bound = values[orbit[0]]
        assert all(values[x] == bound for x in orbit)
        bounds.append((mask(orbit), orbit, bound))
    codes = inclusions = nontrivial = checks = 0
    for code in range(1, 1 << len(words)):
        values = scores(code)
        codes += 1
        for orbit_mask, orbit, bound in bounds:
            if code & orbit_mask != orbit_mask:
                continue
            inclusions += 1
            nontrivial += len(orbit) > 1
            for x in orbit:
                for d in range(n + 1):
                    if values[x][d] > bound[d]:
                        raise ValueError((code, orbit, x, d, values[x][d], bound[d]))
                    checks += 1
    assert (codes, inclusions, nontrivial, checks) == (65535, 1119232, 594944, 9451520)
    print("Subgroups of S4", len(groups))
    print("Distinct permutation orbits", len(orbits))
    print("Nonempty binary codes of length four", codes)
    print("Orbit inclusions", inclusions)
    print("Inclusions with orbit size > 1", nontrivial)
    print("Exact coefficient inequalities", checks)
    print("Violations", 0)


def three_words():
    """Compute best average success directly, without tie weights."""
    code = [0b100, 0b010, 0b001]
    p = Fraction(1, 10)

    def success(subset):
        def probability(x, y):
            d = (x ^ y).bit_count()
            return p**d * (1 - p)**(3 - d)
        return sum(max(probability(x, y) for x in subset)
                   for y in range(8)) / len(subset)

    pairs = list(combinations(code, 2))
    assert all(success(pair) == Fraction(9, 10) for pair in pairs)
    bound = sum(Fraction(1, 2) * len(pair) * success(pair)
                for pair in pairs) / len(code)
    assert success(code) == Fraction(21, 25) <= bound == Fraction(9, 10)
    print("Three-word success", success(code))
    print("Fractional cover bound at s = 0", bound)


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run without -O so that all assertions are enabled.")
    three_words()
    compare_all()
