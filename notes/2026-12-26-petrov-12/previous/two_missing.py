"""Local compatibility at two mixed columns. No external packages."""
from functools import lru_cache

def partitions(bits):
    # All partitions into nonempty parts of sizes 1 and 2, once each.
    if not bits:
        yield ()
        return
    z = bits & -bits
    tail = bits ^ z
    for p in partitions(tail):
        yield (z,) + p
    while tail:
        y = tail & -tail
        for p in partitions(bits ^ z ^ y):
            yield (z | y,) + p
        tail ^= y

def perfect(x, y, D):
    # A common row whose status is constant can be treated as a match
    # of identical entries. If D>=0, the other common row has T=D
    # and is selected only on the left. It was removed from x,y.
    # The code permits an independent choice whether to flip this row
    # at each possible single switch.
    def allowed(a,b):
        for flip in range(1+(D>=0)):
            if (a<0)-(b<0) != flip:
                continue
            # Upon switching, the marked contribution in column 1 loses a
            # and gains b. A possible flip also loses D.
            if (max(a,0) & (flip*D)) == 0 and max(b,0)==max(a,0)+(flip*D):
                return True
        return False

    adj = [sum(1<<j for j,b in enumerate(y) if allowed(a,b)) for a in x]
    adj.sort(key=int.bit_count)
    @lru_cache(None)
    def search(row,used):
        if row==len(x): return True
        rem = adj[row] & ~used
        while rem:
            bit=rem&-rem
            if search(row+1,used|bit): return True
            rem ^= bit
        return False
    return search(0,0)

def main(d):
    masks = [tuple(sorted(p+(0,)*(d-1-len(p))))
             for p in partitions((1<<d)-1) if len(p)<d]
    n = len(masks)
    assert len(set(masks))==n
    cases = success = 0
    for x in masks:
        for y in masks:
            for D in {-1}|{z for z in x if z.bit_count()<=1}:
                a = list(x)+[-1]
                b = list(y)+[-1]
                if D!=-1:
                    a.remove(D)
                    b.remove(-1)
                ok=perfect(a,b,D)
                cases+=1
                success+=int(ok)
                assert ok==(x==y), (x,y,D,ok)
    print(f"d={d} partitions={n} potential_matchings_tests={cases} success={success} unequal_survivors=0 PASS")

if __name__=="__main__":
    if not __debug__: raise RuntimeError("Run without -O")
    for d in (5,6,7): main(d)

