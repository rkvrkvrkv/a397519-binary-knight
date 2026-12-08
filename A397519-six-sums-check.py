"""Check the six-sum research note using only Python 3's standard library.

Run with the published A397519-verification.zip. An optional integer target
prints a representation by six distinct attained values (indexing starts at 0).
One or more consecutive raw binary prefix segments, starting at index zero, can
be supplied in order with --witness-segments. The program checks every indexed
observation they contain as well as the single-row example.
"""

import argparse
from bisect import bisect_left
from hashlib import sha256
from itertools import combinations
import json
from pathlib import Path
import random
from zipfile import ZipFile


ARCHIVE_HASH = 'faa2ba5e4c60bd614e2e5255992bc94b5bd202026035c37e247fbfc4a16b61e6'
BASE = 74_799
OBSERVED_THROUGH = 2_932_385_358_958
THEORETICAL_THROUGH = 4_032_034_699_648
EXAMPLE_INDEX = 20_135_602
EXAMPLE_VALUE = 21_385_357_994


def load_observations(path):
    if sha256(path.read_bytes()).hexdigest() != ARCHIVE_HASH:
        raise ValueError('The ZIP differs from the version used in the note.')
    with ZipFile(path) as archive:
        cert = json.loads(archive.read('index-200m.json'))
    observed = {}
    base_indices = cert['six']['base_indices']
    assert len(base_indices) == BASE + 1 and cert['terms'] == 200_000_000

    def remember(value, index):
        assert value >= 0 and 0 <= index < cert['terms']
        assert value not in observed or observed[value] == index
        observed[value] = index

    for value, index in enumerate(base_indices):
        remember(value, index)
    for value, index in cert['values'].items():
        remember(int(value), index)
    for level in cert['six']['levels'] + cert['six_distinct']:
        for value, index in level['shifts']:
            remember(value, index)
    assert len(set(observed.values())) == len(observed)
    return observed


class DistinctIntervals:
    def __init__(self, base, extra_values, order=6):
        self.base = base
        self.low = [h * (h - 1) // 2 for h in range(order + 1)]
        self.initial = [h * base - self.low[h] for h in range(order + 1)]
        self.upper = self.initial.copy()
        self.history = [[] for _ in self.low]
        for value in sorted(set(extra_values)):
            if value <= base:
                continue
            # Descending h means the (h-1)-term interval still excludes value.
            for h in range(order, 0, -1):
                left = value + self.low[h - 1]
                right = value + self.upper[h - 1]
                if left <= self.upper[h] + 1 and right > self.upper[h]:
                    self.upper[h] = right
                    self.history[h].append((right, value))

    def represent(self, target, h=6):
        if not self.low[h] <= target <= self.upper[h]:
            raise ValueError('Target outside the certified interval')
        if h == 0:
            return []
        if target <= self.initial[h]:
            q, r = divmod(target - self.low[h], h)
            return [q + i + int(i >= h - r) for i in range(h)]
        records = self.history[h]
        i = bisect_left(records, (target, -1))
        _, value = records[i]
        smaller = self.represent(target - value, h - 1)
        assert all(x < value for x in smaller)
        return smaller + [value]


def verify_representations(intervals):
    rng = random.Random(397519)
    for h in range(1, 7):
        lo, hi = intervals.low[h], intervals.upper[h]
        targets = {lo, hi, intervals.initial[h]}
        if intervals.history[h]:
            for _, value in rng.sample(intervals.history[h], min(30, len(intervals.history[h]))):
                if lo <= value <= hi:
                    targets.add(value)
        targets.update(rng.randint(lo, hi) for _ in range(100))
        for n in targets:
            terms = intervals.represent(n, h)
            assert len(terms) == h and len(set(terms)) == h and sum(terms) == n


def check_small_intervals():
    base = 5
    for mask in range(1 << 6):
        extra = [6 + j for j in range(6) if (mask >> j) & 1]
        pool = list(range(base + 1)) + extra
        cert = DistinctIntervals(base, extra)
        for h in range(1, 7):
            exact = {sum(combo) for combo in combinations(pool, h)}
            for n in range(cert.low[h], cert.upper[h] + 1):
                example = cert.represent(n, h)
                assert n in exact and sum(example) == n
                assert len(set(example)) == h and set(example) <= set(pool)


def possible_sums(capacities):
    bits = 1  # bit n is set exactly when n is achievable
    for j, count in enumerate(capacities):
        for _ in range(count):
            bits |= bits << (1 << j)
    return bits


def block_count(pattern):
    """Product of available base-2 block digits, read least significant first."""
    i = 0
    size = len(pattern)
    while i < size and pattern[i] == 0:
        i += 1
    total = max(1, (1 << i) - 1)
    while i < size:
        start = i
        while i < size and pattern[i] == 1:
            i += 1
        run = i - start
        while i < size and pattern[i] == 0:
            i += 1
        gap = i - start - run
        radix = 1 << (run + gap)
        allowed = radix if gap <= 1 else radix - (1 if run == 1 else 3)
        total *= allowed
    return total


def check_mask_lemmas():
    cases = 0
    for k in range(1, 10):
        span = 1 << k
        mask = span - 1
        # The extra physical bit can attack column k-1 from outside the window.
        for previous in range(2 * span):
            blocked = (previous << 1) | (previous >> 1)
            free = mask & ~blocked
            p = [(previous >> j) & 1 for j in range(k)]
            f = [(free >> j) & 1 for j in range(k)]
            actual = possible_sums([4*x + 2*y for x, y in zip(p, f)])
            inside = (actual & ((1 << span) - 1)).bit_count()
            lower = block_count(p)
            assert inside >= lower and (2 * lower) ** 4 >= 13 ** k

            p_high = p + [(previous >> k) & 1]
            seven = possible_sums([5*x + 2*y for x, y in zip(p_high, f + [0])])
            even_targets = ((1 << (2 * span)) - 1) // 3
            assert (seven & even_targets) == even_targets
            cases += 1
    return cases


def single_row_ok(value, k):
    if value < 1 << (k + 6):
        return False
    for j in range(1, k + 1):
        mask = (1 << j) - 1
        if 6 * (mask - (value & mask)) < mask:
            return False
    return True


def check_prefix(paths, observed):
    pairs = sorted((index, value) for value, index in observed.items())
    pairs.append((EXAMPLE_INDEX, EXAMPLE_VALUE))
    pairs.sort()
    cursor, offset = 0, 0
    for path in paths:
        size = path.stat().st_size
        if size % 8:
            raise ValueError('Expected little-endian arrays of uint64 words')
        end = offset + size // 8
        with path.open('rb') as stream:
            while cursor < len(pairs) and pairs[cursor][0] < end:
                index, expected = pairs[cursor]
                stream.seek(8 * (index - offset))
                assert int.from_bytes(stream.read(8), 'little') == expected
                cursor += 1
        offset = end
    if offset <= EXAMPLE_INDEX:
        raise ValueError('The supplied prefix ends before the single-row example')
    return cursor - 1


def check_single_row_criterion():
    for k in range(1, 9):
        span = 1 << k
        for word in range(span):
            counts = [0 if word & (1 << j) else 6 for j in range(k)]
            reachable = possible_sums(counts)
            all_targets = (1 << span) - 1
            assert single_row_ok((1 << (k + 6)) | word, k) == ((reachable & all_targets) == all_targets)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('archive', type=Path)
    parser.add_argument('target', type=int, nargs='?')
    parser.add_argument('--witness-segments', type=Path, nargs='+')
    args = parser.parse_args()
    observed = load_observations(args.archive)
    mersennes = {(1 << j) - 1 for j in range(1, 42)}
    assert mersennes - observed.keys() == {(1 << 40) - 1, (1 << 41) - 1}
    assert len(observed) == 97_137
    finite = DistinctIntervals(BASE, observed)
    extended = DistinctIntervals(BASE, set(observed) | mersennes)
    assert finite.upper[6] == OBSERVED_THROUGH and extended.upper[6] == THEORETICAL_THROUGH
    for intervals in (finite, extended):
        verify_representations(intervals)
    check_small_intervals()
    check_single_row_criterion()
    print('Distinct observations in the certificate:', len(observed))
    print('Observed distinct bounds (orders 1 to 6):', finite.upper[1:])
    print('With guaranteed Mersenne values:', extended.upper[1:])
    print('Mask configurations independently enumerated:', check_mask_lemmas())
    assert single_row_ok(EXAMPLE_VALUE, 28)
    print('The example passes all 28 inequalities and the width test.')
    if args.witness_segments:
        print('Archive value/index pairs matched in the supplied raw prefix:', check_prefix(args.witness_segments, observed))
        print('The single-row example also matches at zero-based index', EXAMPLE_INDEX)
    if args.target is not None:
        terms = extended.represent(args.target)
        print(args.target, '=', ' + '.join(map(str, terms)))
        for x in terms:
            if x in observed:
                print(' ', x, 'observed at zero-based index', observed[x])
            else:
                assert x in mersennes
                print(' ', x, '= 2^%d - 1, guaranteed by greedy minimality' % x.bit_length())


if __name__ == '__main__':
    main()
