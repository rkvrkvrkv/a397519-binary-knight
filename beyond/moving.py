"""Supplementary checks for passing over a short word.
Python 3, no dependencies. The set identities are proved in the text.
"""



def near(xs, d):
    return {t for x in xs for t in (x-d, x+d) if t >= 0}


def block(i, n):
    return set(range(i, i + 2*n, 2))


def verify_sets(i, n):
    # All sites, including the boundary i = 0. Positions without digits have no marks.
    s, t, w = (block(i+h, n) for h in range(3))
    b = max(s)
    prescribed = near(t, 2)
    assert prescribed == set(range(i-1, b+4, 2)) - {-1}
    assert len(prescribed) <= n+2 and s.isdisjoint(prescribed)
    # First move, then a short word of length <= b+2 at u+1.
    assert near(t, 1) <= near(s, 2)
    assert near(w, 1) <= prescribed
    assert near(w, 2) <= near(s, 2) | {b+4}
    assert b+4 > (b+2)-1
    # Constraints inherited by the new word.
    first = sorted(near(w, 2))
    second = sorted(near(block(i+3, n), 2))
    assert set(first[:-1]) <= near(s, 2)
    assert set(second[:-2]) <= near(s, 1)
    # It suffices to check the full one-parity span: taking subsets
    # decreases every required neighborhood. Here D = 2*n-4.
    same = block(i, n-1)
    assert same <= s
    assert near(same, 1) <= prescribed
    assert near(same, 2) <= near(s, 2)
    adjacent = block(i+1, n-1)
    assert adjacent <= t
    assert near(adjacent, 1) <= near(s, 2)
    assert near(adjacent, 2) <= near(s, 1)


def verify_growth(i, n):
    # The long first step expands on both ends. The short first step
    # expands on the right only, at the second turn.
    assert i >= 1
    old = block(i, n)
    b = max(old)
    plus_one = block(i-1, n+1)
    plus_two = block(i, n+1)
    prescribed = near(plus_one, 2)
    assert prescribed.isdisjoint(old)
    assert len(prescribed) <= n+3
    assert near(plus_one, 1) <= near(old, 2)
    assert near(plus_two, 1) <= prescribed
    assert near(plus_two, 2) <= near(old, 2) | {b+4}
    assert max(plus_one) == b+1
    assert max(plus_two) == b+2
    if n >= 3:
        # Either preceding expansion fixes all but at most three sites.
        one_before = near(block(i+1, n-1), 2)
        two_before = near(block(i, n-1), 1)
        assert len(prescribed - one_before) <= 2
        assert len(prescribed - two_before) <= 3


def verify_stops(j, d):
    assert d % 2 == 0 and j >= d+1
    goal = block(j, d//2+1)
    for start in [j-1, j]:
        # Only the number of first-step expansions matters to the endpoints.
        for left_shifts in range(d+1):
            lo = start-left_shifts
            end = block(lo, d+2)
            assert min(end) <= j and max(end) >= j+d+1
            if (j-lo) % 2:
                assert near(goal, 1) <= near(end, 2)
                assert near(goal, 2) <= near(end, 1)
                assert near(goal, 2).isdisjoint(end)
            else:
                assert goal <= end
                assert near(goal, 1).isdisjoint(end)
                assert near(goal, 2) <= near(end, 2)



for i in range(64):
    for n in range(2,34):
        verify_sets(i,n)
        if i:verify_growth(i,n)
for d in range(0,66,2):
    for j in [d+1,d+2,d+15]:
        verify_stops(j,d)
print("Section 16 moving-block checks passed, including all leaf types through span 64.")
