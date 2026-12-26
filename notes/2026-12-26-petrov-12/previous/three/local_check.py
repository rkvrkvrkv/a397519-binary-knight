"""Independent replay of the small square games, Python 3.10+."""
from itertools import permutations
from functools import lru_cache
from collections import Counter
import sys


def insist(cond, reason):
    if not cond:
        raise ValueError(reason)


def root(kind, second):
    cols = [{0, 2, 5}, {0, 3, second}]
    if kind <= 2:
        cols.extend([{1, 2, 3}, {1, 4, 7}])
        cols.append([{2, 4, 7}, {2, 4, 8}, {2, 7, 9}][kind])
    elif kind == 8:
        cols.extend([{1, 3, 7}, {1, 2, 3}])
    else:
        cols.append({1, 3, 4 if kind <= 4 else 7})
        cols.append({1, 2, 4})
        cols.append([{2, 3, 4}, {2, 3, 7}, {3, 4, 7},
                     {3, 7, 8}, {3, 4, 8}][kind - 3])
    return tuple(map(frozenset, cols))


def row(cols, x):
    return tuple(int(x in col) for col in cols)


def profile(cols):
    return tuple(row(cols, x) for x in [5, 6, 0, 1])


def can_increase(cols, kind, expected):
    shown = profile(cols)
    if shown != expected:
        return shown > expected
    tail = [row(cols, x) for x in range(2, 10) if x not in [5, 6]]
    if kind <= 2:
        target = ((1,0,1,0), (0,1,1,0))
    else:
        target = ((1,0,1,1), (0,1,0,0))
    a, b = sorted(tail, reverse=True)[:2]
    if (a[:4], b[:4]) > target:
        return True
    return (kind <= 2 and (a[:4], b[:4]) == target and a[4] and b[4])


def can_finish(cols, kind, ini):
    inside = set(range(len(cols)))
    if any((left - inside) != (right - inside) for left, right in zip(cols, ini)):
        return False
    if any((i in cols[j]) != (j in cols[i]) for i in inside for j in inside):
        return False
    if 0 in cols[0]:
        return True
    if kind in [0,1,8] or 1 not in cols[0]:
        return False
    h, = (cols[0] & inside) - {1}
    f, = (cols[1] & inside) - {0}
    return f == 1 or f == h or f in cols[f] or h in cols[f]


def code(cols):
    return tuple(sorted(sum(1 << x for x in col) for col in cols))


def decode(masks):
    return tuple(frozenset(x for x in range(10) if b & 1 << x) for b in masks)


def game(kind, second, records):
    ini = root(kind, second)
    m = len(ini)
    demand = Counter(x for col in ini for x in col)
    expected = profile(ini)

    @lru_cache(maxsize=None)
    def terminal(board):
        for cols in permutations(decode(board)):
            if can_finish(cols, kind, ini) or can_increase(cols, kind, expected):
                return True
        return False

    solved = set()
    cases = 0
    for line in records:
        insist(len(line) == m+2, "record length")
        board, i, j = line[:-2], line[-2], line[-1]
        insist(0 <= i < j < m and board not in solved, "move or duplicate")
        cols = decode(board)
        insist(all(len(c) == 3 for c in cols) and code(cols) == board, "bad columns")
        insist(Counter(x for c in cols for x in c) == demand, "changed margins")
        X, Y = sorted(cols[i]-cols[j]), sorted(cols[j]-cols[i])
        insist(2 <= len(X) == len(Y) <= 3, "trivial pair")
        for perm in permutations(Y):
            cases += 1
            for x, y in zip(X, perm):
                part = list(cols)
                part[i] = (cols[i]-{x}) | {y}
                part[j] = (cols[j]-{y}) | {x}
                key = code(part)
                if key in solved or terminal(key):
                    break
            else:
                raise ValueError(("uncovered pairing", kind, second, board, perm))
        solved.add(board)
    insist(code(ini) in solved or terminal(code(ini)), "root not proved")
    return cases


def check(lines):
    expected = {(k, r) for k in range(9) for r in (5, 6)}
    blocks = {}
    for line in lines:
        fields = line.split()
        insist(fields, "empty record")
        if fields[0] == "game":
            name = tuple(map(int, fields[1:]))
            insist(name in expected and name not in blocks, "unexpected game")
            records = blocks[name] = []
        else:
            insist(blocks, "no header")
            records.append(tuple(map(int, fields)))
    insist(set(blocks) == expected, "missing game")
    pairings = sum(game(*case, moves) for case, moves in blocks.items())
    return len(blocks), sum(map(len, blocks.values())), pairings


if __name__ == "__main__":
    with open(sys.argv[1] if len(sys.argv)>1 else "local.cert") as f:
        print("PASS games, moves, pairings", *check(f))

