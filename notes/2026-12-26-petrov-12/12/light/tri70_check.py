"""Decode the exceptional matrices, checking witnesses by integral max flow."""
import sys
from itertools import combinations
from pathlib import Path


def feasible(rows, W):
    # vertices 0..6 colors, 7..18 owners, 19 source, 20 sink
    residual = [[0] * 21 for _ in range(21)]
    for c in range(7):
        residual[19][c] = 5
    for i, row in enumerate(rows):
        if i not in W:
            residual[7+i][20] = 5
            for c, a in enumerate(row):
                residual[c][7+i] = a
    for _ in range(35):
        q = [19]
        prev = {19: 19}
        for v in q:
            for w, a in enumerate(residual[v]):
                if a and w not in prev:
                    prev[w] = v
                    q.append(w)
        if 20 not in prev:
            return False
        j = 20
        while j != 19:
            v = prev[j]
            residual[v][j] -= 1
            residual[j][v] += 1
            j = v
    return True


def check(line, all_counts):
    z = line.split()
    assert len(z) == 14
    rows = [tuple(map(int, row)) for row in z[:12]]
    assert all(len(row) == sum(row) == 7 for row in rows)
    assert all(sum(col) == 12 for col in zip(*rows))
    assert rows == sorted(rows, reverse=True)
    assert list(zip(*rows)) == sorted(zip(*rows), reverse=True)
    W = [i for i in range(12) if (int(z[-2]) >> i) & 1]
    assert len(W) == 3 and feasible(rows, W)
    total = 0
    for T in combinations(range(12), 3):
        p, q, r, *_ = sorted(map(sum, zip(*(rows[i] for i in T))), reverse=True)
        assert p > 7 or p + q > 12 or p + q + r > 17
        if all_counts:
            total += feasible(rows, T)
    if all_counts:
        assert total == int(z[-1])
    return int(z[-1])


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError("Run without -O")
    lines = Path(__file__).with_name('tri70.cert').read_text().splitlines()
    assert len(set(lines)) == len(lines)
    all_counts = '--all' in sys.argv
    counts = [check(line, all_counts) for line in lines]
    print('OK', len(lines), 'witnesses checked')
    if all_counts:
        print('minimum count on exceptions', min(counts))
