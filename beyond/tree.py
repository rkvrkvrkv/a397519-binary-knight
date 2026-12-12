"""Finite regression tests for Section 14. These do not replace induction."""
from itertools import combinations


def near(sites, d):
    return {y for x in sites for y in (x-d,x+d) if y >= 0}


def check(target):
    b = target[-1]
    radius = (b-target[0])//2
    # Positions indexed by the time remaining, including both endpoints.
    marks = [set() for _ in range(radius+1)]

    def split(sites):
        center = (sites[0]+sites[-1])//2
        r = center-sites[0]
        marks[r].add(center)
        if len(sites)==1:
            return
        pivot = len(sites)//2
        for half in [sites[:pivot],sites[pivot:]]:
            child = (half[0]+half[-1])//2
            s = child-half[0]
            assert abs(center-child)==r-s>0
            sign = 1 if child>center else -1
            for i in range(1,r-s):
                marks[r-i].add(center+i*sign)
            split(half)

    split(target)
    assert marks[0]==set(target)
    cost = 0
    weight = 0
    previous = set()
    for i in range(radius,0,-1):
        parent = marks[i] | {p+2 for p in marks[i]}
        children = marks[i-1] | {q+2 for q in marks[i-1]}
        assert near(children,1)<=near(parent,2)
        assert not parent & near(children,2)
        assert max(parent|near(children,2))<=b+4
        fresh = near(children,2) - near(previous,2)
        h = len(marks[i-1])
        if i<radius:
            for q in marks[i-1]:
                assert any(abs(q-p) in (0,2) for p in marks[i+1])
                assert len(near({q,q+2},2)-near(previous,2))<=1
            assert len(fresh)<=h
        else:
            assert len(fresh)<=5
        cost += 1+len(parent)+len(fresh)
        weight += h
        previous = parent
    assert weight <= (1+(len(target)-1).bit_length())*radius
    assert cost <= radius + 3*weight + 6
    assert cost <= 6 + (4+3*(len(target)-1).bit_length())*radius

count = 0
for parity in range(2):
    for size in range(1,13):
        for sites in combinations(range(parity,24,2),size):
            check(sites)
            count += 1
assert count==8190
print("Splitting construction:",count,"cases passed.")
