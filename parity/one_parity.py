#!/usr/bin/env python3
"""Finite checks and constructive formulas for the A397519 parity theorem.

Python 3.10+, standard library. Run without arguments to check local steps.
An optional positive integer prints two summands, six summands if possible,
and a pair of attained values whose difference is the input. The mathematical
proof for all lengths is in the accompanying note. No sequence file is needed.
"""
from argparse import ArgumentParser
from itertools import combinations, product


def attacks(sites, offset):
    return {j + delta for j in sites for delta in (-offset, offset) if j + delta >= 0}


def subsets(sites):
    sites = sorted(sites)
    for count in range(len(sites) + 1):
        for chosen in combinations(sites, count):
            yield set(chosen)


def check_implication(row, forbidden):
    """For a fixed X, some forbidden set is free one or two steps later.

    U is the row before X. V follows X. Only U and V sites which could
    attack at least one tested target need to be retained. Dropping other
    zeros only removes constraints on legality.
    """
    before = set().union(*(attacks(s, 1) for s in forbidden))
    after = set().union(*(attacks(s, 2) for s in forbidden))
    from_x = attacks(row, 2)
    for u in subsets(before - from_x):
        blocked_next = attacks(u, 1) | from_x
        if any(s.isdisjoint(blocked_next) for s in forbidden):
            continue
        for v in subsets(after - from_x - attacks(u, 1)):
            blocked_later = attacks(row, 1) | attacks(v, 2)
            assert any(s.isdisjoint(blocked_later) for s in forbidden), (u, row, v)


def check_propagation():
    for j in range(231):
        check_implication({j + 1, j + 3}, [{j, j + 2}])
    check_implication({5}, [{0, 2}, {4, 6}])
    for i in range(73):
        d = 5 + 3*i
        check_implication({d + 3}, [{d}, {d + 2, d + 4}])

    # The free-set rules in triples, independently derived from raw coordinates.
    d = 8
    for a0, a1, a2, b0, b1, b2 in product(".LR", repeat=6):
        def positions(s):
            return {d + 3*(i-1) + (-1 if symbol == "L" else 1)
                    for i, symbol in enumerate(s) if symbol != "."}
        a, b = positions([a0, a1, a2]), positions([b0, b1, b2])
        hits = attacks(a, 1) | attacks(b, 2)
        assert (d in hits) == (a1 != "." or b0 == "R" or b2 == "L")
        assert bool({d-1, d+1} & hits) == (b1 != "." or a0 == "R" or a2 == "L")
    print("Propagation and the two triple rules passed.")


def adjacent(x, y):
    """Necessary restrictions on consecutive coded rows in the interior."""
    if any(a+b in ("LR", "RL") for a, b in zip(x, y)):
        return False
    for i in range(1, len(x)-1):
        if x[i] == "." and y[i-1] != "R" and y[i+1] != "L":
            return False
        if y[i] == "." and x[i-1] != "R" and x[i+1] != "L":
            return False
    return True


def two_steps(x, z):
    for i in range(len(x)-1):
        if x[i] == "R" and z[i+1] == "L":
            return False
        if x[i+1] == "L" and z[i] == "R":
            return False
    return True


def words(n):
    return ["".join(w) for w in product(".LR", repeat=n)]


def check_order_and_sparse():
    # A thin L ... R at distance 2 or 3 cannot be in a regular three-row window.
    for gap in (2, 3):
        x = ".L" + "."*(gap-1) + "R."
        window = words(len(x))
        before = [u for u in window if adjacent(u, x)]
        after = [y for y in window if adjacent(x, y)]
        assert not any(two_steps(u, y) for u in before for y in after)

    # For arbitrary gap >= 4 the two endpoints have these same local windows.
    for y in words(3):
        if adjacent("L..", y):
            assert y[2] == "L"
        if adjacent(".R.", y):
            assert y[1] == "R"

    # Every empty middle site in a sparse successor sees an R on its left
    # and an L on its right within distance two.
    windows = words(5)
    sparse = []
    for x in windows:
        occupied = [i for i, ch in enumerate(x) if ch != "."]
        if all(j-i >= 3 for i, j in combinations(occupied, 2)):
            sparse.append(x)
    holes = 0
    for x in sparse:
        for y in windows:
            if adjacent(x, y) and y[2] == ".":
                holes += 1
                assert "R" in y[:2] and "L" in y[3:]
    assert holes > 0

    for h in range(73):
        exceptional = {1, 2, 71, 72} | set(range(h-3, h+3))
        assert len(exceptional) <= 10
    assert (72 - 10 + 2)//3 == 21
    assert 73 * 2**11 < 2**18
    assert 2**21 > 4 * (2 * 73 * 2**11)
    print("Order, sparse successor and counting constants passed.")


def zero_bits(x):
    return ((1 << max(1, x.bit_length())) - 1) ^ x


def even_mask(width):
    return (4**((width+1)//2) - 1)//3


def one_parity(x):
    zeros = zero_bits(x)
    even = even_mask(x.bit_length())
    return not (zeros & even and zeros & ~even)


def check_prefix_and_growth():
    # Preservation of outside coordinates and multiplicity of shortening.
    for w in range(1, 8):
        mask = (1 << w)-1
        for width in range(w+2, w+7):
            count = {}
            for x in range(1 << (width-1), 1 << width):
                parent = (1 << (width-2)) | (x & ((1 << (width-2))-1))
                assert (parent | mask) < x
                assert zero_bits(parent) & ~mask & ~zero_bits(x) == 0
                count[parent] = count.get(parent, 0) + 1
            assert set(count.values()) == {2}
    for size in range(3, 257):
        a = set(range(size-1, -1, -2))
        b = set(range(size, -1, -2))
        assert attacks(b, 1) <= attacks(a, 2)
        assert attacks(a, 2).isdisjoint(b)
        assert max(attacks(b, 2)) < size+3
    # Directly enumerate the shortened images for small windows with a fixed
    # pair of guard bits kept outside a variable middle block. Each new word
    # must have no newly created zero. Recovering a predecessor takes only
    # the erased high bit and the original block.
    for blocks in (1, 2, 3):
        size = 3*blocks
        low = 1 << (size+2)
        images = {}
        original_blocks = set()
        for source in range(low, 2*low):
            middle = (zero_bits(source) >> 1) & ((1 << size)-1)
            if any((middle >> (3*i)) & 7 not in (0, 1, 4) for i in range(blocks)):
                continue
            original_blocks.add(middle)
            for take in subsets([i for i in range(size) if (middle >> i) & 1]):
                bits = sum(1 << (i+1) for i in take)
                parent = (low-1) ^ (bits | (zero_bits(source) & 1))
                assert parent < source and not zero_bits(parent) & ~zero_bits(source)
                images.setdefault(parent, set()).add(source)
        assert max(map(len, images.values())) == 2*len(original_blocks)
    print("Prefix shortening, multiplicities and parity extension passed.")


def two_summands(n):
    """Two distinct values whose zero positions each have one parity."""
    if n < 1:
        raise ValueError("A positive target is required")
    r = (n+1).bit_length()-1
    mersenne = (1 << r)-1
    deficit = 2*mersenne-n
    if deficit == 0:
        q = 1 << (r-1)
        return 3*q-1, q-1
    even = deficit & even_mask(r)
    odd = deficit ^ even
    return mersenne-even, mersenne-odd


SMALL_SIX = {sum(c): c for c in combinations(range(8), 6)}


def six_summands(n):
    if n < 15:
        raise ValueError("Six distinct nonnegative terms require n >= 15")
    if n < 21:
        return SMALL_SIX[n]
    return (0, 1, 2, 3, *two_summands(n-6))


def gap_pair(n, extra=0):
    """Two attained values x,y with x-y=n. Increase extra for larger pairs."""
    u = v = j = 0
    while n:
        bit = n % 2
        if j % 2 == 0:
            u |= bit << j
        else:
            v |= bit << j
        n = (n-bit)//(-2)
        j += 1
    m = (1 << (j+1+extra))-1
    return m-v, m-u


def check_formulas():
    assert set(SMALL_SIX) == set(range(15, 28))
    # Recompute the initial terms directly, including zero as a one-cell word.
    history = []
    used = set()
    for _ in range(12):
        banned = set()
        if history:
            banned |= attacks(history[-1], 2)
        if len(history) > 1:
            banned |= attacks(history[-2], 1)
        x = 0
        while x in used or any(zero_bits(x) & (1 << j) for j in banned):
            x += 1
        used.add(x)
        history.append({j for j in range(max(1, x.bit_length())) if not x & (1 << j)})
    assert set(range(8)) <= used

    def audit(n):
        a, b = two_summands(n)
        assert a != b and min(a, b) >= 0 and a+b == n
        assert one_parity(a) and one_parity(b)
        if n >= 3:
            assert min(a, b) >= 1
        if n >= 15:
            six = six_summands(n)
            assert len(set(six)) == 6 and sum(six) == n
            assert all(x in used or one_parity(x) for x in six)
        x, y = gap_pair(n)
        assert x-y == n and one_parity(x) and one_parity(y)

    for n in range(1, 100001):
        audit(n)
    for k in (3, 8, 63, 64, 128, 512, 1024):
        for delta in range(-4, 5):
            audit((1 << k)+delta)
    for n in (397519, 4032034699649, 10**100+397519):
        audit(n)
    print("All formulas passed through 100,000, plus dyadic boundaries and large examples.")


def check_three_pairs():
    """Finite local steps of the three-pair argument, independently of data."""
    even_block = {1, 3}
    odd_block = {0, 2, 4}
    # Consequence of a row containing 0,2,3: no sources for 0 or 1
    # on the third following turn. If those three sites are jointly free
    # infinitely often, the greedy rule produces such rows at unbounded times.
    triple = {0, 2, 3}
    assert attacks({0, 1}, 1) <= attacks(triple, 2)
    assert attacks({0, 1}, 2) <= attacks(triple, 1)
    assert {1, 3} <= attacks({1, 3}, 2)
    # Once aligned, the free sites in one phase imply the blocked sites
    # through the three forbidden pairs and the forbidden triple.
    forbidden = [{1, 0}, {1, 2}, {1, 4}, triple]
    for free, deny in [({0, 2}, even_block), ({1}, odd_block)]:
        assert attacks(free, 1) <= deny
        assert attacks(free, 2) <= (odd_block if deny == even_block else even_block)
        assert all(any(s <= free | {d} for s in forbidden) for d in deny)
    # An odd-list word with bit 5 zero forces bit 1 free two turns later.
    assert attacks({1}, 1).isdisjoint(set(range(1, 8, 2)))
    assert attacks({1}, 2) <= attacks({5}, 2)

    def zeros(p, i, r):
        return {k for k in range(p, r-1, 2) if not (i >> (k//2)) & 1}

    exceptions = {(0, 9): (set(), set()), (0, 10): ({0, 4}, set()),
                  (0, 11): ({0, 4}, {1}), (1, 3): ({1}, {0, 2}),
                  (1, 4): (set(), set()), (1, 5): ({3}, {0}), (1, 6): ({1}, {4})}
    for r in range(14, 129):
        for (p, i), holes in exceptions.items():
            same, other = set(range(p, r-1, 2)), set(range(1-p, r-1, 2))
            z = zeros(p, i, r)
            blocked_here = odd_block if p else even_block
            blocked_prev = even_block if p else odd_block
            assert z & {p, p+2, p+4}
            assert attacks(same, 2) <= attacks(z, 2) | blocked_prev
            assert attacks(same, 1) <= attacks(z, 1) | blocked_here
            # The prior row may be longer than r, including at the first turn.
            assert attacks(other, 1) <= attacks(z, 2) | blocked_prev
            assert (same - attacks(z, 2), other - attacks(z, 1)) == holes
            assert holes[0] <= blocked_prev and holes[1] <= blocked_here
    # Overestimate attacks from higher variable bits by assuming they are zero.
    def hits(p, i, q, j):
        return attacks(zeros(p, i, 16), 1) | attacks(zeros(q, j, 16), 2)
    xs = {x for x in range(8) if {0, 4} <= hits(1, x, 0, 10)}
    ys = {y for y in range(8) if 0 in hits(1, y, 0, 11)}
    assert xs == {0, 2, 4} and ys == {0, 2, 4, 6}
    aa = {a for a in range(8) if {0, 2} <= hits(1, 3, 0, a)}
    cc = {c for c in range(8) if 0 in hits(1, 5, 0, c)}
    assert aa == {0, 1, 4} and cc == {0, 1, 4, 5}
    for p, starts, steps in [(1, xs, 1), (0, aa, 2)]:
        for i in starts:
            for j in range(i, i+steps):
                old = zeros(p, j, 15)
                new = zeros(p, j+1, 15)
                assert new & {p, p+2, p+4}  # successor must be in the given phase
                assert old - new <= ({1} if p else {0, 2})
            assert i+steps not in (ys if p else cc)
    print("Three fixed pairs: phases, seven special words and both orders passed.")


def hit(s, d):
    return s << d | s >> d

def low():
    def mask(s):return sum(1<<j for j in s)
    patterns=[(0,1),(1,2,3,5),(1,3,5,6),(0,2,4,7)]
    for s,d in zip(patterns,(4,47,107,150)):
        assert mask(s)+1==d
        for r in range(9,256):assert ((1<<r)-1)^((1<<r)-d)==mask(s)
    for p in (0,1):
        active=mask(range(p,8,2))
        for v in range(1024):
            if v&255&~active:continue
            for u in range(1024):
                if u&active or hit(v,2)&u:continue
                f=255&~(hit(v,1)|hit(u,2))
                assert not active&63&~f
                if f&3==3 or f&13==13 or f&48==48 or not f&~active:continue
                assert any(f&mask(s)==mask(s) for s in patterns[1:])
    print("Fixed low-column alternatives and four deficits passed.")


if __name__ == "__main__":
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("target", type=int, nargs="?")
    args = parser.parse_args()
    if args.target is not None:
        if args.target <= 0:
            parser.error("target must be positive")
        print(args.target, "=", " + ".join(map(str, two_summands(args.target))))
        if args.target >= 15:
            print(args.target, "=", " + ".join(map(str, six_summands(args.target))))
        print(args.target, "=", " - ".join(map(str, gap_pair(args.target))))
    else:
        if not __debug__:
            parser.error("Run checks without the -O or -OO option")
        check_propagation()
        check_order_and_sparse()
        check_prefix_and_growth()
        check_formulas()
        check_three_pairs()
        low()
