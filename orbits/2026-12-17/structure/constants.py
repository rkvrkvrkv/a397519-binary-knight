#!/usr/bin/env python3
"""Final independent inequalities linking several endpoint comparisons. Bits."""
from fractions import Fraction as F
import json
from certify import S, neglog, groups, spectra, entropy
from short_bounds import Dhi
def highlog(x):return F(neglog(1,x)[1],S)
def run():
    output={}
    h0,h1=entropy([1,9],10)
    assert h1*10**6<468996*S
    assert (S-h0)*10**6<531005*S
    h=F(468996,10**6)
    maxh=F(98661,10**5)
    avh=F(93531,10**5)
    assert (1+highlog(3))/6<F(431,1000)
    assert h+F(431,1000)<avh
    assert h+highlog(11)/10<avh
    for q,a,b,ma,mb in [(5,353552,318280,93865,90338),(7,351975,311396,88782,88782)]:
        tail=highlog(q)/(q*(q-1))
        m=h+tail+F(a,10**6);z=h+tail+F(b,10**6)
        assert m<F(ma,10**5)<=maxh
        assert z<F(mb,10**5)<=avh
        output[str(q)]={"max_below":float(m),"mean_below":float(z)}
    outer=F(S-entropy([1,3],4)[0]+Dhi(25,10,100),S)
    assert outer<avh-h<maxh-h
    assert 1-F(h0,S)-(1-maxh)<F(517615,10**6)
    assert 1-avh==F(6469,10**5)
    assert F(30,32)*F(neglog(1,5)[0],S)/5>F(435361,10**6)
    output["outer_upper"]=float(outer)
    output["max_gap"]=float(1-maxh)
    output["mean_gap"]=float(1-avh)
    print(json.dumps(output,indent=2))
if __name__=="__main__":
    if not __debug__:raise SystemExit("Never use -O")
    run()
