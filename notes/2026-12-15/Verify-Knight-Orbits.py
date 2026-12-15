"""Finite examples for the note on A397519 and matching orbits, 15 Dec 2026.

Python 3.10+ without third-party modules. Counts small examples, checks the
greedy sequence, constructs two cyclic inner matchings, and verifies the
rounding of the three rate bounds by integer arithmetic. These tests do
not establish the asymptotic statements or check the Lean projects.
"""
from itertools import combinations, product
from math import comb, isqrt

def zeros(x):
    return (1 << max(1, x.bit_length())) - 1 - x

def knight():
    """Search increasing high prefixes; one bitset represents 4096 suffixes."""
    width = 12
    size = 1 << width
    full = (1 << size) - 1
    # In block 0 zeros to the left of the leading bit are not displayed.
    usable = []
    for padded in (False, True):
        elementary = [sum(1 << x for x in range(size)
                          if (x >> i) & 1 or (not padded and x < (1 << i) and (x or i)))
                      for i in range(width)]
        masks = [full]
        for constraint in elementary:
            masks += [previous & constraint for previous in masks]
        usable.append(masks)
    left = {}
    first = 0
    a = b = 0
    while True:
        forbidden = (a >> 1) | (a << 1) | (b >> 2) | (b << 2)
        low, high = forbidden % size, forbidden >> width
        while not left.get(first, full):
            first += 1
        block = first
        while True:
            if block:
                holes = zeros(block) & high
                if holes:
                    j = holes.bit_length()
                    block = ((block >> j) << j) | (high & ((1 << j) - 1))
            candidates = left.get(block, full) & usable[bool(block)][low]
            if candidates:
                least = candidates & -candidates
                left[block] = left.get(block, full) ^ least
                value = block * size + least.bit_length() - 1
                break
            block += 1
        a, b = b, zeros(value)
        assert not b & forbidden
        yield value

def knight_reference():
    """Independently enumerate allowed words from short to long at each step."""
    used = {0}
    yield 0
    previous, older = 1, 0
    while True:
        forbidden = (previous << 2) | (previous >> 2) | (older << 1) | (older >> 1)
        leading = 1
        found = False
        while not found:
            mask = leading - 1
            base = leading | (mask & forbidden)
            free = mask & ~forbidden
            extra = 0
            while True:
                value = base | extra
                if value not in used:
                    found = True
                    break
                extra = (extra - free) & free
                if extra == 0:
                    break
            if not found:
                leading <<= 1
        used.add(value)
        older, previous = previous, mask ^ (value - leading)
        yield value

def cube(m):
    return [(1 << (2*m))-1-sum(bit << (2*j) for j, bit in enumerate(bits))
            for bits in product(range(2), repeat=m)]

def check_numbers():
    A = cube(10)
    N = len(A)
    assert len(set(A)) == N == 1024
    pending = set(A)
    prefix = [0,1,2,3,6,4,7,15,5,8,13,31,21,10,23,11,29,14,37,30,61,26,
              53,27,55,42,63,43,85,46,87,47,12,28,79,95,9,25,127,111,
              20,62,119,18,183,126,22,38,54,190,86,110,94,174,118,175,214,191,215,58,93,59,117,106]
    reference = knight_reference()
    hits = {11194:1065, 16058:1275, 11966:1139, 15022:1189}
    assert set(hits) <= set(cube(7))
    assert 11194*16058 == 11966*15022 == 179753252
    examples = {2**r - 3: i for r, i in enumerate(
        [1,8,10,16,20,64,80,115,215,374,636,992,1120,2115,3853,5654,8770,14098,24989], 2)}
    hits.update(examples)
    for index, value in enumerate(knight()):
        assert next(reference) == value, index
        if index < len(prefix):
            assert value == prefix[index]
        if value in hits:
            assert hits.pop(value) == index
        pending.discard(value)
        if not pending:
            assert not hits
            assert (index, value) == (28_304, 1_048_571)
            print("Generators agree on", index+1, "terms.")
            print("A397519: last of the 1024 targets", value, "at index", index, "(zero-based)")
            break
        assert index < 20_000_000, "computation limit"
    sums = len({a+b for a in A for b in A})
    products = len({a*b for a in A for b in range(1, N+1)})
    assert sums == 3**10 and products == 1_045_908
    print("Sums and products:", sums, products)

def rotate(x, i):
    return x[i:] + x[:i]

def check_rows(b):
    h = b//2
    assert b == 2*h + 1
    rows = set()
    for S in combinations(range(b), h):
        pattern = tuple(int(i in S) for i in range(b))
        if min(rotate(pattern,i) for i in range(b)) != pattern:
            continue
        rest = [i for i in range(b) if i not in S]
        for digits in product((1,2), repeat=h):
            x = [0]*b
            y = [0]*b
            for i,j,z in zip(S, rest, digits):
                x[i],y[j] = z,z
            y[rest[-1]] = 1
            rows.update((rotate(tuple(x),i), rotate(tuple(y),i)) for i in range(b))
    m = comb(b,h) * (1 << h)
    assert len(rows) == len({x for x,y in rows}) == len({y for x,y in rows}) == m
    assert all(not any(u*v for u,v in zip(x,y)) and (rotate(x,1),rotate(y,1)) in rows for x,y in rows)
    return m

def check_rates():
    p = 1_000_133
    assert all(p%d for d in range(2, isqrt(p)+1))
    # p^max(sqrt(p),25) < 2^p by rounding the exponent up.
    assert p**(isqrt(p)+1) < 1 << p
    for n,b,bound in ((p-1,7,1156),(p+1,9,1185)):
        k, rem = divmod(n,b)
        assert rem == 0
        m = check_rows(b)
        # Exact safe rounding using integer powers and bit lengths.
        # It suffices to bound the logarithms themselves to 1/10000.
        lo = (m**10000).bit_length()-1
        hi = ((k+1)**10000).bit_length()
        assert k*lo - m*hi > 10 * bound * n
        print("n =", n, "b =", b, "m =", m, "k =", k, "rate >", bound/1000)
    print("Prime", p, "verified. Middle rate <= 1 by the group argument in the note.")

if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Run Python without -O to enable assertions")
    check_rates()
    check_numbers()
