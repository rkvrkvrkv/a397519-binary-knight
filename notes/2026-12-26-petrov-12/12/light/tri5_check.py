"""Recompute the profiles and the search counts in tri5.cert, using only Python."""
from functools import lru_cache
from itertools import combinations_with_replacement, combinations
from collections import Counter
import sys


def profiles():
    yield (0, 5, 0, "00000")
    for h in range(1, 4):
        for m in range(3, 7):
            for b in combinations_with_replacement(range(5), m):
                r = 25-sum(5-x for x in b)
                if sum(12-x for x in b) > 5*(12-h):
                    continue
                if h == 1 and (r not in (11, 12) or r == 11 and m == 6):
                    continue
                if h == 2 and not (7 <= r <= 11 and m <= 4):
                    continue
                if h == 3 and not (8 <= r <= 11 and m <= 4):
                    continue
                yield h, m, r, ''.join(map(str, b))


@lru_cache(None)
def lines(m, hidden):
    return sorted(tuple(w.count(i) for i in range(m+1))
                  for w in combinations_with_replacement(range(m+1), 5)
                  if w.count(m) <= hidden)


def verify(case):
    h, m, r, text = case
    b = tuple(map(int, text))
    depth = 12-h
    spare = 5*depth-sum(12-x for x in b)
    rows = lines(m, min(5, spare))
    width = len(rows)
    complete = (1 << width)-1
    counts = [0]*(depth+1)
    # Represent a whole subset of rows by one Python integer.
    fits = [[sum(1 << i for i,v in enumerate(rows) if v[j] <= cap)
             for cap in range(6)] for j in range(m+1)]

    def box(cap):
        permitted = complete
        for j, v in enumerate(cap):
            if v < 0:
                return 0
            if v < 5:
                permitted &= fits[j][v]
        return permitted

    first = sum(1 << i for i, v in enumerate(rows)
                if all(b[j] != b[j+1] or v[j] <= v[j+1] for j in range(m-1)))
    # An acceptable pair has at most ten units across all colors.
    # Its rank condition is equivalent to leaving at most ten free
    # positions of the residual capacities after insertion.
    bad = [complete] * width
    if h:
        for i,v in enumerate(rows):
            choices = box([5-t for t in v])
            while choices:
                x = choices & -choices
                choices -= x
                j = x.bit_length()-1
                excess = sum(max(0, 5-b[k]-v[k]-rows[j][k]) for k in range(m))
                if excess <= 10:
                    bad[i] ^= x
    else:
        finish = [[box([5-x-y for x, y in zip(v, w)]) for w in rows] for v in rows]

    prefix = []
    def visit(left, options):
        z = len(prefix)
        counts[z] += 1
        if z == depth:
            raise ValueError(('witness', case, [rows[i] for i in prefix]))
        choices = options & box(left) & fits[0][min(5, left[0]//(depth-z))]
        if not z:
            choices &= first
        while choices:
            i = choices.bit_length()-1
            choices ^= 1 << i
            suffix = options & ~((1 << i)-1)
            if h:
                suffix &= bad[i]
            else:
                for p in prefix:
                    suffix &= ~finish[p][i]
            prefix.append(i)
            visit(tuple(u-v for u,v in zip(left,rows[i])), suffix)
            prefix.pop()

    visit(tuple(12-x for x in b)+(spare,), complete)
    return counts


if __name__ == '__main__':
    data = {}
    with open(sys.argv[1] if len(sys.argv)>1 else 'tri5.cert', encoding='ascii') as file:
        for line in file:
            h, m, r, b, *z = line.split()
            key = int(h), int(m), int(r), b
            if key in data:
                raise ValueError('repeated profile')
            data[key] = list(map(int, z))
    if set(data) != set(profiles()):
        raise ValueError('wrong set of profiles')
    count, nodes = Counter(), Counter()
    for case in sorted(data):
        result = verify(case)
        if result != data[case] or result[-1] != 0:
            raise ValueError((case, result, data[case]))
        count[case[0]] += 1
        nodes[case[0]] += sum(result)
    print('PASS profiles', sorted(count.items()), 'nodes', sorted(nodes.items()))
