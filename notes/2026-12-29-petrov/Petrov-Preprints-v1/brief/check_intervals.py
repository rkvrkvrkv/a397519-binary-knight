"""One round without cyclic interval weights. Python 3.9+, no dependencies.

The search tests the fixed multiplicities, with no restriction on the cyclic
order of a single owner's balls. The second test actually swaps ball IDs.
"""
from itertools import combinations
from math import comb
from pathlib import Path
import csv
import sys


def mark_patterns(d, pure, mixed):
    """I starts at 0. Tile I with pure runs (length d) and single A marks.
    When I fills the circle, cut just before any tile, by rotation.
    """
    for marks in combinations(range(pure + mixed), mixed):
        yield tuple(d * j - (d - 1) * i for i, j in enumerate(marks))


def can_partition(choices):
    """Choose one d-1 slot set per marked A, with no B slot used twice."""
    if not all(choices):
        return False
    choices = sorted(choices, key=len)

    def visit(i, used):
        if i == len(choices):
            return True  # total number of selected B slots equals the length of J
        return any(visit(i + 1, used | mask) for mask in choices[i] if not used & mask)

    return visit(0, 0)


def search(d, pure, mixed):
    """One block: pure copies of A^d and mixed copies of AB^(d-1)."""
    N = pure*d + mixed
    assert (d-1)*mixed == N
    patterns = list(mark_patterns(d, pure, mixed))
    assert len(patterns) == comb(pure+mixed, mixed)
    trials = fits = 0
    by_length = {}
    # Unused slots of this block alone can be deleted. At most 2N then remain.
    for T in range(N, 2*N + 1):
        possible = 0
        # J is 0..N-1 in coordinates relative to the beginning of J.
        options = []
        for a in range(T):
            masks = set()
            for offset in range(d):
                slots = [(a - offset + j) % T for j in range(d) if j != offset]
                if max(slots) < N:
                    masks.add(sum(1 << x for x in slots))
            options.append(tuple(sorted(masks)))
        for start_J in range(T):
            rel = [options[(a - start_J) % T] for a in range(N)]
            for pattern in patterns:
                trials += 1
                if can_partition([rel[a] for a in pattern]):
                    possible += 1
        fits += possible
        by_length[T] = possible
    return trials, fits, by_length


def build_swaps():
    """Owner 10*g+i, i=0..9. Ball 6*owner+j, j=0..5. Group g has
    colors 2*g and 2*g+1. Number all owners, balls and colors from zero.
    """
    groups = range(3)
    balls = {}
    cells = {}
    for g in groups:
        for i in range(10):
            owner = 10*g + i
            for h in groups:  # destination group of the layer
                types = [0,0] if i < 4 else ([0,1] if (i-4)//2 == h else [1,1])
                for j, t in enumerate(types):
                    b = 6*owner + 2*h + j
                    balls[b] = (owner, 2*g + t)
                cells.setdefault((g,h,tuple(types)), []).append((6*owner + 2*h, 6*owner + 2*h + 1))
    aa, ab, bb = (0,0), (0,1), (1,1)
    pairs = []
    for g in groups:
        for a,b in zip(cells[g,g,aa], cells[g,g,bb]):
            pairs.append((a[1],b[0]))
    for g,h in combinations(groups,2):
        for i in range(4):
            left = [cells[g,h,t][i] for t in (aa,bb)]
            right = [cells[h,g,t][i] for t in (aa,bb)]
            for u in range(2):
                for v in range(2):
                    pairs.append((left[u][v],right[v][u]))
        for a,b in zip(cells[g,h,ab],cells[h,g,ab]):
            pairs.extend([(a[0], b[0]),(a[1], b[1])])
    return balls, pairs


def check_swaps(balls, pairs):
    """Independent checks from the physical IDs, ignoring the layers."""
    assert set(balls) == set(range(180)) and len(pairs) == 72
    for i in range(30):
        colors = sorted(c for u,c in balls.values() if u == i)
        a = 2*(i//10)
        assert colors == ([a]*6 if i%10 < 4 else [a]+[a+1]*5)
    assert [sum(c == j for u,c in balls.values()) for j in range(6)] == [30]*6
    seen = set()
    destination = {i:u for i,(u,c) in balls.items()}
    for a,b in pairs:
        assert a not in seen and b not in seen
        assert balls[a][0] != balls[b][0]
        seen.update((a,b))
        destination[a], destination[b] = destination[b], destination[a]
    assert len(balls)-len(seen) == 36
    for i in range(30):
        assert sorted(balls[b][1] for b,u in destination.items() if u==i) == list(range(6))


def main():
    if not __debug__:
        raise SystemExit("Run without -O so that all assertions are enabled.")
    # Small positive control A^3, 3 AB^2.
    control = search(3,1,3)
    assert control[1] > 0
    print("Positive control d=3: feasible lengths", [t for t,n in control[2].items() if n])
    total, fits, dist = search(6,4,6)
    assert total == 210*sum(range(30,61)) and not fits
    print(f"T=30..60: {total} (T, start of J, tiling of I) triples, {fits} feasible")
    balls, pairs = build_swaps()
    check_swaps(balls, pairs)
    print("Verified 180 balls, 72 disjoint swaps, 36 fixed balls, all 6 colors at each of 30 owners")
    if '--csv' in sys.argv:
        with Path('swaps.csv').open('w',newline='',encoding='utf-8') as f:
            writer = csv.writer(f)
            writer.writerow(('ball_1','owner_1','color_1','ball_2','owner_2','color_2'))
            for a,b in pairs:
                writer.writerow((a,*balls[a],b,*balls[b]))


if __name__ == '__main__':
    main()
