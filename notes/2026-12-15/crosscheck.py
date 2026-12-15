"""Recount the self-products by high product intervals, including squares.

Python 3 with NumPy. Compare every column of products.csv. The default runs
through k=12. Use 'python3 crosscheck.py 16' for the largest run.
"""
import csv
from pathlib import Path
import sys
import numpy as np


def values(k):
    # Independent digit construction by subtracting an even-position mask.
    return np.array(sorted((1 << (2*k)) - 1 - sum(((i >> bit) & 1) << (2*bit)
                         for bit in range(k)) for i in range(1 << k)), dtype=np.uint64)


def check(k):
    v = values(k)
    n = len(v)
    # A product x*y in [lo, hi] belongs to exactly one interval, even
    # if it occurs several times. Use x <= y and exact integer division.
    row = np.arange(n, dtype=np.int64)
    span = 1 << (4*k)
    width = span // (1 << max(0, 2*k-23))
    pairs = lost = multiple = first = 0
    maximum = 1
    for lo in range(0, span, width):
        hi = lo + width - 1
        if hi < int(v[0])**2:
            continue
        a = np.searchsorted(v, (np.uint64(lo-1) // v) + np.uint64(1)) if lo else row
        b = np.searchsorted(v, np.uint64(hi) // v, side='right')
        a = np.maximum(row, a)
        sizes = np.maximum(0, b-a)
        arr = np.empty(int(sizes.sum()), dtype=np.uint64)
        offset = 0
        for i in np.flatnonzero(sizes):
            end = offset + int(sizes[i])
            np.multiply(v[i], v[a[i]:b[i]], out=arr[offset:end])
            offset = end
        assert offset == arr.size
        pairs += offset
        arr.sort()
        repeats = np.flatnonzero(arr[1:] == arr[:-1])
        if repeats.size:
            if not first:
                first = int(arr[repeats[0]])
            lost += repeats.size
            groups = np.split(repeats, np.flatnonzero(np.diff(repeats) != 1)+1)
            multiple += len(groups)
            maximum = max(maximum, 1 + max(map(len, groups)))
        del arr
    assert pairs == n*(n+1)//2
    return [k,n,pairs,pairs-lost,lost,multiple,maximum,first]


if __name__ == '__main__':
    limit = int(sys.argv[1]) if len(sys.argv)>1 else 12
    if not 1 <= limit <= 16 or not __debug__:
        raise ValueError("use k from 1 to 16 and enable assertions")
    with Path(__file__).with_name("products.csv").open() as f:
        rows = list(csv.reader(f))[1:]
    for k in range(1,limit+1):
        actual = check(k)
        assert actual == list(map(int,rows[k-1])), actual
        if k == 7:
            v = list(map(int,values(k)))
            assert [(x,y) for x in v for y in v if x<=y and x*y == actual[-1]] == [
                (11194,16058), (11966,15022)]
        print("verified", *actual, flush=True)
