"""Additional reproducibility checks for Matching-Codes, outside the v1 ZIP.

For every nonempty support on 4 x 4, compare the square's cardinality with
a direct augmenting-path computation. Also test decoding on a fixed sample.
Run with ordinary Python 3.10+ and assertions enabled.
"""
from itertools import product
from random import Random

from products import Cell, Exact, Orbit


def graph(mask):
    return [(x, y) for x in range(4) for y in range(4)
            if (mask >> (4 * x + y)) & 1]


def direct_square(edges):
    """Expand all word pairs and match left vertices one at a time."""
    adj = [[] for _ in range(16)]
    for x, y in edges:
        for a, b in edges:
            adj[4*x + a].append(4*y + b)
    owner = [-1] * 16

    def augment(i, seen):
        for v in adj[i]:
            if seen[v]:
                continue
            seen[v] = True
            if owner[v] < 0 or augment(owner[v], seen):
                owner[v] = i
                return True
        return False

    return sum(augment(i, [False] * 16) for i in range(16))


def projections(code, edges):
    """Check all valid messages against both projection dictionaries."""
    tables = [{}, {}]
    for j in range(code.size):
        x, y = code.encode(j)
        assert len(x) == len(y) and all(p in edges for p in zip(x, y))
        assert x not in tables[0] and y not in tables[1]
        assert code.decode(x, 0) == code.decode(y, 1) == j
        tables[0][x] = tables[1][y] = j
    return tables


def test_squares():
    messages = rejected = sampled = 0
    for mask in range(1, 65536):
        edges = graph(mask)
        code = Exact(edges, 2)
        assert code.size == direct_square(edges), mask
        if mask % 59 != 1:
            continue
        sampled += 1
        tables = projections(code, edges)
        messages += code.size
        for side in (0, 1):
            for word in product(range(4), repeat=2):
                try:
                    decoded = code.decode(word, side)
                except ValueError:
                    assert word not in tables[side], (mask, side, word)
                    rejected += 1
                else:
                    assert word in tables[side] and decoded == tables[side][word], (mask, side, word)
        Exact.table.cache_clear()
        Cell.flip.cache_clear()
    print("4x4 squares: 65535 supports. Full membership on", sampled,
          "supports,", messages, "messages,", rejected, "rejections.")


def test_orbits():
    tested = messages = 0
    for mask in Random(12841).sample(range(1, 65536), 70):
        edges = graph(mask)
        if direct_square(edges) == 1:
            continue
        for marked in (True, False):
            code = Orbit(edges, 3, 5, marked=marked)
            projections(code, edges)
            messages += code.size
            tested += 1
    print("Projection checks:", tested, "orbit codes,", messages, "messages.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Re-run without -O and with PYTHONOPTIMIZE unset.")
    test_squares()
    test_orbits()
