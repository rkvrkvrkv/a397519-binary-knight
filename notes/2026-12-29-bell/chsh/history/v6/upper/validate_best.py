"""Cross-check all 240 rational channel pieces and the threshold. No network."""
import os,sys,json
from fractions import Fraction as F
from pathlib import Path
from math import isqrt
if not __debug__: raise RuntimeError("Enable assertions")
os.chdir(Path(__file__).parent)
sys.argv[1:]=['best.json']
import positive as a
import dettilt as b
assert b.k_request==a.k==F(661583226,1000000000)
S=10**36
lo=F(isqrt(2*S*S),S)
assert lo**2<2<(lo+F(1,S))**2
upper=2*(lo+F(1,S))-1/(2*a.k)
assert upper<F("2.07266431161828")
assert a.D==b.D and a.W==b.weights==[31483574, 50375293, 220360068, 388264086, 309516979]
assert a.r_count==b.r_count==5 and a.rot==b.rot==2
assert a.knots==b.K==24 and a.P==b.knots and a.delta==b.delta==F(6,10**9)
assert a.ds['scale']==1999470
cnt=n=0
for j in range(10):
    for i,channel in enumerate(a.family(j)):
        comp=b.channel(i,j)
        assert len(channel)==len(comp)
        for A,B in zip(channel,comp):
            assert {(e,0):(v,0) for e,v in enumerate(A) if v}==dict(B)
            n+=1
        cnt+=1
print(cnt,"channel pieces and",n,"coefficient polynomials identical")
print("Certified rounding", -(-upper*10**14//1),"times 10^-14")

