"""Reproduce the hand proof in residues.md using only Python 3.10+."""
import csv
from collections import Counter
from pathlib import Path


def positions(digits):
    return {int(i) for i in digits}


def near(s, distance):
    return {i + j for i in s for j in (distance, -distance) if i + j >= 0}


def check_inclusions():
    implications = [
        (["01", "124"], "01", False),
        (["023", "234"], "01", True),
        (["45", "02568", "13479"], "45", False),
        (["1467", "2358", "1278"], "45", True),
    ]
    tested = []
    for sources, target, shifted in implications:
        for digits in sources:
            m, s = positions(digits), positions(target)
            assert near(s, 1) <= near(m, 2 if shifted else 1)
            assert near(s, 2) <= near(m, 1 if shifted else 2)
            tested.append(m)
    m = positions("2378")
    assert near(positions("023"), 1) <= near(m, 1)
    assert near(positions("023"), 2) - near(m, 2) == {2}
    assert near(positions("45"), 2) <= near(m, 1)
    assert near(positions("45"), 1) - near(m, 2) == {3}
    assert 3 in near({2}, 1)
    assert near(positions("01"), 1) <= positions("012")
    assert near(positions("01"), 2) <= near(positions("45"), 2)
    return tested + [m]


def counts(m):
    return 512 + 2*m + 3 + 2*(64*(m+2) + 128) + 3 + 16*(m+3) + 32


def run():
    forbidden = check_inclusions()
    assert len(forbidden) == 11
    assert counts(0) == 1110 and counts(1) - counts(0) == 146
    low_counts = Counter()
    rows = []
    for v in range(1024):
        zeros = {j for j in range(10) if not (v >> j) & 1}
        excluded = any(mask <= zeros for mask in forbidden)
        rows.append((v, int(excluded)))
        if not excluded:
            low_counts[tuple(sorted(zeros & set(range(6))))] += 1
    assert len(low_counts) == 30
    assert Counter(low_counts.values()) == {16: 21, 12: 6, 10: 1, 8: 2}
    for words, size in [("12 23 123 125 14 025", 12), ("134", 10), ("235 1235", 8)]:
        for word in words.split():
            assert low_counts[tuple(map(int, word))] == size
    assert sum(low_counts.values()) == 434
    with Path(__file__).with_name("residues.csv").open("w", newline="", encoding="utf-8") as f:
        out = csv.writer(f, lineterminator="\n")
        out.writerow(["value_mod_1024", "excluded_on_tail_if_H1_2_fails"])
        out.writerows(rows)
    print("All 11 implications passed. 434 allowed and 590 excluded residues.")
    print("Finite bound: 146 times the count of jointly free 0,1 plus 1110.")


if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run with assertions enabled.")
    run()
