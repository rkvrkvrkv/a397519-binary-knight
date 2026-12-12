"""Independent finite comparisons. No numerical data enter the proof.
Fast generator adapted from parity/experiment.py in the project repository,
commit cf933c86e8ebef2f829652de55bb6454a9d892a1.
OEIS b-file https://oeis.org/A397519/b397519.txt retrieved 12 Dec 2026.
Compare SHA-256 of canonical 'index value\\n' data, no network needed.
"""
from hashlib import sha256
from itertools import islice
from sys import argv
from collections import Counter

DIGEST = "13e9308fe528b6e3662d49a902bad28d8c853cfbccd30046396bc096c239be70"


def zeros(x):
    return ((1<<max(1,x.bit_length()))-1)^x

def greedy():
    yield 0
    used={0}
    mex=1
    V,U=0,1
    cursors={}
    while True:
        forbid=(V<<1)|(V>>1)|(U<<2)|(U>>2)
        r=mex.bit_length()
        while True:
            lead=1<<(r-1)
            req=forbid&(lead-1)
            free=(lead-1)^req
            key=(lead,req)
            # Round the lower bound up to the first value with the required ones.
            v=max(cursors.get(key,lead|req),mex)
            if v<2*lead and (req&~v):
                lo=(1<<(req&~v).bit_length())-1
                v=(v&~lo)|(req&lo)
            while v<2*lead and v in used:
                low=v&free
                if low==free:
                    v=2*lead
                    break
                v=lead|req|((low-free)&free)
            cursors[key]=v
            if v<2*lead:break
            r+=1
        used.add(v)
        while mex in used:mex+=1
        V,U=U,zeros(v)
        yield v


def direct(n):
    """Check all candidates below 2^19 by a bitset sieve for the first 10,001 terms.
    A nonempty set on each iteration certifies the unrestricted minimum."""
    cap = 1 << 19
    def digits(x):
        return {i for i,d in enumerate(bin(x)[2:][::-1]) if d=="0"}
    # A bit j is present and zero at integers x>=2^(j+1) whose
    # remainder modulo 2^(j+1) is below 2^j. Handle zero separately.
    remaining = (1 << cap) - 1
    zero = {}
    for j in range(18):
        half = 1 << j
        period = half << 1
        repeated = ((1 << cap)-1) // ((1 << period)-1)
        zero[j] = (repeated - 1) * ((1 << half)-1)
    zero[0] |= 1
    old, last = set(), set()
    for _ in range(n):
        blocked = {i+d for i in old for d in (-1,1)} | {i+d for i in last for d in (-2,2)}
        available = remaining
        for j in blocked:
            available &= ~zero.get(j,0)
        assert available
        low = available & -available
        x = low.bit_length()-1
        remaining ^= low
        yield x
        old, last = last, digits(x)

def illustrate(n):
    pairs = "01 03 12 14".split()
    masks = [sum(1<<int(i) for i in s) for s in pairs]
    counts = Counter()
    v = u = 0
    mt = dt = f01 = 0
    digest = sha256()
    plain = direct(10001)
    prev=[]
    g24=longest=0
    singles = {}
    values = {}
    for t, x in enumerate(islice(greedy(), n)):
        if t < 10001:
            assert x == next(plain), t
            digest.update(f"{t} {x}\n".encode("ascii"))
        z = zeros(x)
        blocked = (u<<2)|(u>>2)|(v<<1)|(v>>1)
        assert not z & blocked
        any_m = any_d = False
        for name, mask in zip(pairs, masks):
            if mask & z == mask:
                counts[name] += 1
                any_m = True
            if not (blocked & mask):
                any_d = True
        mt += any_m
        dt += any_d
        f01 += int(not blocked&3)
        # Section 14. Compare exact masks only when the interval is ordinary.
        f=~blocked
        ordinary=not (f&(f>>1)&127 or f&330==330 or f&660==660)
        if not ordinary:
            g24=0
        elif g24 or f&20==20:
            assert f&31==(10 if g24%2 else 21)
            g24+=1
            longest=max(longest,g24)
        if t<20:prev.append(x)
        v, u = u, z
        if x and z.bit_count()==1:
            singles[x]=t
        if x>0 and (x+4)&(x+3)==0 and x%4==0:
            values[x]=t
    assert digest.hexdigest()==DIGEST
    print("First 20 terms:",prev)
    print("Longest alternating run from Section 14 within ordinary turns:",longest)
    print("Both generators match all 10,001 OEIS rows via SHA-256:", DIGEST)
    print("N =",n,"M_N =",mt,"D_N =",dt,"free 01 =",f01)
    print("Actual counts (overlap allowed):", "  ".join(f"{p}={counts[p]}" for p in pairs))
    if n==1000000:
        assert (mt,dt,f01,counts["01"]) == (196872,219516,91255,81517)
        assert values[33554428] == 715932
    r=2
    while all((1<<r)-1-(1<<j) in singles for j in range(r-1)):
        r+=1
    print("All single-zero words through length",r-1,"observed.")
    print("First length with an unobserved single-zero word =",r)
    print("Selected mixed family 2^r - 4 (r>=3). Observed value:index",sorted(values.items()))
    print("Finite data only. No inference of positive density for a mixed pair.")

if __name__ == "__main__":
    if not __debug__:
        raise SystemExit("Run without -O.")
    illustrate(max(10001, int(argv[1]) if len(argv)>1 else 1000000))
