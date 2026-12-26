"""Audit every prefix of the low-value snapshot. A regenerated visits.bin is optional.
Bit x % 8 of byte x // 8 records whether x appeared by the 373,300,000th term.
The snapshot alone certifies counts conditional on this visit record.
"""
from pathlib import Path
import sys
from array import array
if not __debug__: raise SystemExit("Please leave assertions enabled.")
N=373300000
K=1<<22
bits=Path(__file__).with_name('coverage.bin').read_bytes()
assert len(bits)==K//8
if len(sys.argv)>1:
    v=array("I")
    with open(sys.argv[1],"rb") as f:v.fromfile(f,K)
    assert v.itemsize==4
    for i,t in enumerate(v):
        assert (t<N)==bool(bits[i//8] & (1<<(i%8))), (i,t)
    print("All",K,"membership bits agree with the regenerated first visits.")
seen=0
last_full=full=0
first_bad=None
for i in range(K):
    seen+=(bits[i//8]>>(i%8))&1
    if seen==i+1:full=seen
    if first_bad is None and 4*seen<3*(i+1):
        first_bad=i+1
    if i+1==2241418: at_end=seen
assert (full,first_bad,at_end,seen)==(132617,2241419,1681064,2793165)
print("First absent integer",full)
print("All initial intervals through X =",first_bad-1,"have coverage >= 3/4")
print("Hits at that endpoint",at_end)
print("First endpoint below 3/4",first_bad)
print("Total below 2^22",seen)
