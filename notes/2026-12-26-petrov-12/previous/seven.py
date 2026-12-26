"""Suffix game for the 12x12 prefix 3968,3968,3968,3680,3608.
Run without arguments to solve directly, with --write file to serialize,
or with the certificate path to replay. Python 3.10+ with no dependencies.
"""
from functools import lru_cache
from itertools import combinations, permutations
from pathlib import Path
import sys

degree = (3,3,3,3,2,2,2)
groups = [p + q for p in permutations(range(4)) for q in permutations(range(4,7))]
images = [[sum((m >> j & 1) << p[j] for j in range(7)) for m in range(128)]
          for p in groups]
masks = {k: [m for m in range(128) if m.bit_count() == k] for k in (2,3)}


def ordered(a):
    return tuple(sorted(a[:4], reverse=True) + sorted(a[4:], reverse=True))


@lru_cache(None)
def canonical(a):
    return max(ordered([t[m] for m in a]) for t in images)


def generate(a=(), left=degree):
    i = len(a)
    if i == 7:
        yield a
        return
    for m in masks[degree[i]]:
        if i not in (0,4) and m > a[-1]:
            continue
        nxt = tuple(left[j] - (m >> j & 1) for j in range(7))
        if min(nxt) < 0 or max(nxt) > 6-i:
            continue
        b = a + (m,)
        if canonical(b) == b:
            yield from generate(b, nxt)


def symmetric(a, k):
    if not 0 <= k < len(images):
        return False
    b = [images[k][m] for m in a]
    return all((b[i] >> j & 1) == (b[j] >> i & 1)
               for i in range(7) for j in range(i))


def wins(a, i, j, won):
    if not 0 <= i < j < 7:
        return False
    p = (1 << i) | (1 << j)
    x = [k for k, m in enumerate(a) if m & p == 1 << i]
    y = [k for k, m in enumerate(a) if m & p == 1 << j]
    if not y or len(y) > len(x):
        return False
    for v in permutations(x, len(y)):
        pairs = [(1 << u) | (1 << w) for u, w in zip(y,v)]
        for s in range(1, 1 << len(y)):
            f = sum(b for k, b in enumerate(pairs) if s >> k & 1)
            trial = ordered([m ^ p if f >> k & 1 else m for k, m in enumerate(a)])
            if canonical(trial) in won:
                break
        else:
            return False
    return True


def find(states):
    won = set()
    for a in states:
        for k in range(len(images)):
            if symmetric(a, k):
                won.add(a)
                yield (*a, -1, k)
                break
    while True:
        prev = len(won)
        for a in states:
            if a in won:
                continue
            for i, j in combinations(range(7), 2):
                if wins(a, i, j, won):
                    won.add(a)
                    yield (*a, i, j)
                    break
        if prev == len(won):
            return


def replay(states, cert):
    need = set(states)
    won = set()
    base = 0
    for record in cert:
        if len(record) != 9:
            raise ValueError("record length")
        a = tuple(record[:7])
        i, j = record[7:]
        if a not in need or a in won:
            raise ValueError("invalid or repeated state")
        if i == -1:
            if not symmetric(a, j):
                raise ValueError("failed symmetry")
            base += 1
        elif not wins(a, i, j, won):
            raise ValueError("move not verified")
        won.add(a)
    if need != won or len(need) != 925:
        raise ValueError("missing states")
    print(f"PASS states={len(won)} symmetric={base} moves={len(won)-base}")


if __name__ == "__main__":
    states = list(generate())
    if len(sys.argv) == 1:
        cert = list(find(states))
    elif len(sys.argv) == 3 and sys.argv[1] == "--write":
        cert = list(find(states))
        Path(sys.argv[2]).write_text("".join(" ".join(map(str,z))+"\n" for z in cert),
                                     encoding="ascii")
    elif len(sys.argv) == 2:
        cert = [tuple(map(int, line.split()))
                for line in Path(sys.argv[1]).read_text(encoding="ascii").splitlines()]
    else:
        raise SystemExit("Usage: python3 seven.py [--write FILE | FILE]")
    replay(states, cert)
