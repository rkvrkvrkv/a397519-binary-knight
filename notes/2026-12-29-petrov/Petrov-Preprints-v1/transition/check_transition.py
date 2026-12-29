"""Two exchanges, three spectra. Standard library only, Python 3.10+.
Run from any directory. Input CSV columns are owner, global colour and copy
index for each of the two balls. All three indices are zero-based. --export
regenerates the three files for h=0. No claim of minimizing swaps.
"""
from pathlib import Path
import sys
import csv
from collections import Counter
HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE.parent / "spectra"))
import direct
import Swaps
if not __debug__:
    raise RuntimeError("Run without -O")

def block(h, t):
    k = 17 + 2*h
    assert h >= 0 and t in (0, 1, 2)
    return [[3*k, 0, 0], [3*k, 0, 0], [12+2*h, 8+h-t, 31+3*h+t],
            [1, 3*k-1, 0], [1, 3*k-2, 1], [1, 6, 3*k-7],
            [2, 6+h+t, 43+5*h-t]]

def neutral(k):
    return [[a*k for a in row] for row in
            [(3,0,0),(3,0,0),(1,2,0),(0,3,0),(0,2,1),(0,0,3),(0,0,3)]]

def schedules(h):
    # Each word lists local owner indices (1..7) in columns A, B and C.
    doubled = [('-36',6+2*h),('-63',11),('346',9+2*h),('436',2),
               ('243',51+6*h),('247',40+4*h),('27-',11+2*h),('75-',4),
               ('57-',2),('157',44+6*h),('175',1),('156',50+6*h),
               ('165',1),('136',6),('3-6',15+2*h),('6-3',2)]
    single = [('-63',6),('-36',4+h),('6-3',1),('3-6',6+h),('1-6',3),
              ('146',24+3*h),('147',24+3*h),('74-',2),('47-',1),('27-',7+h),
              ('257',17+2*h),('253',26+3*h),('235',1),('536',1),('356',6+h)]
    return doubled, single

def interval(a):
    assert any(a) and sum(x and not a[i-1] for i,x in enumerate(a)) <= 1

def schedule(M, scale, runs):
    seen = [[0]*3 for _ in range(7)]
    for w,n in runs:
        assert n > 0 and len(w) == 3 and w != '---'
        active = w.replace('-','')
        assert len(set(active)) == len(active)
        for c,i in enumerate(w):
            if i != '-':
                assert i in '1234567'
                seen[int(i)-1][c] += n
    assert seen == [[scale*x for x in row] for row in M]
    for i in '1234567':
        interval([i in w for w,_ in runs])
    for c in range(3):
        interval([w[c] != '-' for w,_ in runs])
    return sum(n for w,n in runs)

def all_h():
    # Every numerical expression checked here is affine in h. Check identities
    # at h=0,1 and nonnegative slopes for each lower bound. Word order is fixed.
    lower = []
    for h in (0,1):
        k = 17+2*h
        bounds = []
        for t in (0,1,2):
            M = block(h,t)
            assert all(sum(row)==3*k for row in M)
            assert all(sum(col)==7*k for col in zip(*M))
            bounds.extend(sum(M,[]))
            if t < 2:
                d = [x-y for x,y in zip(sum(block(h,t+1),[]),sum(M,[]))]
                assert [(i,x) for i,x in enumerate(d) if x] == [(7,-1),(8,1),(19,1),(20,-1)]
                A = sum(M,[])
                assert direct.params(A) == (k,0,0,0,0,1,0,1,1,1,6,2,6+h+t)
                scores = direct.scores(A)
                assert len(scores)==20 and min(scores)>0
                bounds.extend(scores)
                assert 2*(2+6+h+t)-k == 2*t-1
        for t,s,runs,T in [(1,2,schedules(h)[0],255+30*h),
                           (2,1,schedules(h)[1],129+15*h)]:
            assert schedule(block(h,t),s,runs) == T
            bounds.extend(n for w,n in runs)
            bounds.extend([T-7*k*s,21*k*s-T])
        lower.append(bounds)
    assert len(lower[0]) == len(lower[1])
    assert all(0<=a<=b for a,b in zip(*lower))
    print("PASS affine identities, 20 strict inequalities for t=0,1, positive schedules for t=1,2")

def address(b):
    g,i,c,r=b
    return (7*g+i,3*g+c,r)

HEAD = ('owner1','color1','copy1','owner2','color2','copy2')

def verify_csv(k, blocks, rows):
    # Replay every swap independently of the generator, using global indices.
    initial = {(7*g+i,3*g+c,r):3*g+c for g,M in enumerate(blocks)
               for i,row in enumerate(M) for c,n in enumerate(row) for r in range(n)}
    assert len(initial) == 21*k*k
    end = initial.copy()
    used = set()
    for row in rows:
        a,b = tuple(row[:3]),tuple(row[3:])
        assert a in initial and b in initial and a[0]!=b[0] and a[1]!=b[1]
        assert a not in used and b not in used
        used.update((a,b))
        end[a],end[b] = initial[b],initial[a]
    assert Counter((b[0],color) for b,color in end.items()) == Counter(
        (i,c) for i in range(7*k) for c in range(3*k))
    return len(end),len(used)//2,len(end)-len(used)

def replay(h,t):
    k = 17+2*h
    blocks = [block(h,t)] + [neutral(k) for _ in range(k-1)]
    pairs,_ = Swaps.construct(blocks,2,1)
    result = Swaps.verify(blocks,pairs)
    rows = [address(a)+address(b) for a,b in pairs]
    assert verify_csv(k,blocks,rows) == result
    if not h:
        f=HERE / f"moves-{t}.csv"
        if '--export' in sys.argv:
            with f.open('w',newline='') as fp:
                w=csv.writer(fp,lineterminator='\n')
                w.writerow(HEAD)
                w.writerows(rows)
        with f.open(newline='') as fp:
            r=csv.reader(fp)
            assert tuple(next(r)) == HEAD
            assert verify_csv(k,blocks,[list(map(int,row)) for row in r]) == (6069,2958,153)
    print(f"PASS h={h} t={t} balls/pairs/fixed = {result}")

if __name__ == '__main__':
    all_h()
    for h in (0,1):
        for t in range(3):
            replay(h,t)

