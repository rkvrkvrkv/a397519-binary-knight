#!/usr/bin/env python3
"""Integer checks for the overlap of the two regimes in Orbit-Frontier."""
from certify import S, neglog, groups, entropy, validate
from short_bounds import best, endpoint
import short_bounds
from certify import spectra
import json
from fractions import Fraction as F
def upper(num,den):return -((-num)//den)
def checktilt(g,data):
    q=len(g);nt=1<<q
    a=[ [sum(((x>>i)&1)<<pi[i] for i in range(q)) for x in range(nt)] for pi in g]
    used=set()
    peak=0;total=0
    for i in range(nt):
        orb={t[i] for t in a}
        if i!=min(orb):continue
        used.add(str(i))
        w=data[str(i)]; den=sum(w)
        assert len(w)==nt and all(type(n) is int and n>0 for n in w)
        # Stabilizer invariance holds for q<=7 except possibly rounding. The
        # certificate symmetrizes explicitly before taking any entropy.
        stab=[u for u in a if u[i]==i]
        w=[sum(w[u[x]] for u in stab) for x in range(nt)]
        den*=len(stab)
        assert sum(w)==den
        avg=[sum(w[u[x]] for u in a) for x in range(nt)]
        assert sum(avg)==den*q
        h=entropy(w,den)[0]
        ha=entropy(avg,den*q)[1]
        z=sum(n*(x^i).bit_count() for x,n in enumerate(w))
        for t in [100,104]:
            neg1=neglog(t,1000)[1]
            neg0=neglog(1000-t,1000)[1]
            kl=upper(z*neg1+(den*q-z)*neg0-den*h,q*den)
            peak=max(peak,kl)
            assert kl*1000<248*S
        total+=len(orb)*upper(ha-h,q)
    assert used==set(data)
    assert total*10000<651*nt*S
    return {"max_divergence":peak/S,"J_average_upper":total/(nt*S)}
def ball(p,u,A,loss_floor):
    # p and u expressed in thousandths. Tangent parameter A in millionths.
    a=F(A,10**6)
    z=4*F(p,1000)*(1-F(p,1000))
    assert 4*a*(1-a)<=z*z          # slope in h is nonpositive
    h=entropy([u,1000-u],1000)[0]
    hcross=upper(u*neglog(A,10**6)[1]+(1000-u)*neglog(10**6-A,10**6)[1],1000)
    k=S-2*h+hcross
    assert 2*F(u,1000)*(1-F(u,1000))<F(31,100)
    assert 31*neglog(z.numerator,z.denominator)[1]*1000<200*248*S
    assert S-h<loss_floor and k<loss_floor+248*S//1000
    return dict(p=p/1000,u=u/1000,tangent=float(a),center_cost_upper=(S-h)/S,
                energy_cost_upper=k/S,R_lower=loss_floor/S,
                overlap_margin=(loss_floor+248*S//1000-k)/S)
if __name__=="__main__":
    if not __debug__:raise SystemExit("Never use -O")
    data=json.load(open("tilts.json"))
    out={}
    short_bounds.DATA=[]
    for name,g in groups():
        if len(g)>7:continue
        validate(g)
        out[name]=checktilt(g,data[name])
        short_bounds.DATA.append((name,len(g),spectra(g)))
    assert best(104,1000,1)[0]*10000>3131*S
    out["cells"]=[ball(100,182,33523,best(102,1000,1)[0]),
                  ball(102,184,34768,best(104,1000,1)[0])]
    print(json.dumps(out,indent=2))
