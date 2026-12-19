#!/usr/bin/env python3
"""Verify the length-15 certificate with integer arithmetic.

Each grid is stored by columns. All rectangles have equal diagonal products,
so a Sidon subset can contain each row pair in at most one column. A column
keeping u cells contributes at least u-1 pairs. Thus in an r by n grid at
most n + r*(r-1)/2 cells survive. The grids use disjoint sets of words.

The default lower bound requires no search or collision enumeration.
With --full, enumerate all conflicts to check that 107 deletions suffice.
"""
from itertools import combinations
import json
from pathlib import Path
import sys


def grid_bound(grids, support):
    used = set()
    bound = 0
    for grid in grids:
        r, n = len(grid[0]), len(grid)
        assert r >= 2 and n >= 2 and all(len(col) == r for col in grid)
        cells = set().union(*grid)
        assert len(cells) == r*n and cells <= support and not cells & used
        used |= cells
        for u, v in combinations(grid, 2):
            for i, j in combinations(range(r), 2):
                assert u[i]*v[j] == u[j]*v[i]
        bound += r*n - n - r*(r-1)//2
    return bound


def verify(full=False):
    data = json.loads(Path(__file__).with_name('sidon15.json').read_text())
    words = {0}
    for _ in range(15):
        words = {4*x + d for x in words for d in (2, 3)}
    deleted = set(data['delete'])
    assert len(deleted) == len(data['delete']) == 107 and deleted <= words
    used, conflicts, total, count = set(), set(), 0, 0
    assert len(data['components']) == 45
    for block in data['components']:
        edges = block['edges']
        support = set().union(*edges)
        assert support <= words and not support & used
        used |= support
        for e in edges:
            a, b, c, d = e
            assert a < b < c < d and a*d == b*c
            assert deleted.intersection(e)
            conflicts.add(((a, d), (b, c)))
        bound = grid_bound(block['grids'], support)
        count += len(block['grids'])
        assert bound == block['minimum'] == len(deleted & support)
        total += bound
    assert total == 107 and len(conflicts) == 273
    print(f'Checked 273 product equalities. {count} disjoint grids force at least 107 deletions.')
    if full:
        from sidon import sparse
        assert sparse(sorted(words)) == conflicts
        print('Complete enumeration agrees. Removing the listed 107 words suffices.')
        print('Maximum multiplicative Sidon size at length 15 = 32661.')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Assertions required. Run without -O.')
    verify('--full' in sys.argv)
