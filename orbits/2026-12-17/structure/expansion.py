#!/usr/bin/env python3
"""High-precision numbers in the asymptotic expansion. Nats unless labeled bits."""
import mpmath as mp
import json
from itertools import product
mp.mp.dps=75
def expansion(p):
    p=mp.mpf(p);l=mp.log((1-p)/p);log2=mp.log(2)
    C=log2+p*mp.log(p)+(1-p)*mp.log(1-p)
    q=5
    words=list(product((0,1),repeat=q))
    rot=lambda x,j:x[j:]+x[:j]
    orb=lambda x:sorted(set(rot(x,j) for j in range(q)))
    reps=[x for x in words if orb(x)[0]==x]
    k=len(reps)
    def prob(x,y):
        d=sum(a!=b for a,b in zip(x,y))
        return p**d*(1-p)**(q-d)
    P0=mp.matrix([mp.mpf(len(orb(x)))/2**q for x in reps])
    Q=mp.matrix([[sum(prob(rot(x,j),y) for j in range(q))/q for y in words] for x in reps])
    b=mp.matrix(k,1)
    vi=mp.matrix(k,1)
    for i,x in enumerate(reps):
        w=[prob(x,y) for y in words]
        info=[mp.log(v/Q[i,j]) for j,v in enumerate(w)]
        b[i]=mp.fdot(w,info)/q
        vi[i]=mp.fdot(w,[(z-q*b[i])**2 for z in info])/q
    B=mp.fdot(P0,b);mu=C-B
    V=p*(1-p)*l**2;A=mp.sqrt(2*V);H=mp.sqrt(2*mp.fdot(P0,vi))
    L=2-l*(1-2*p)/3
    J=(Q*Q.T)*2**q/q
    # T embeds a k-1 vector in the zero-sum subspace.
    T=mp.matrix(k,k-1)
    for j in range(k-1):T[j,j]=1;T[k-1,j]=-1
    v=T*mp.lu_solve(T.T*J*T,T.T*b)/(2*mu)
    gain=(v.T*J*v)[0]
    assert abs(mp.fdot(v,b)-2*mu*gain)<mp.mpf("1e-50")
    assert abs(sum(v))<mp.mpf("1e-50") and gain>0
    G0=2*L/A**2+(1-H/A)/mu
    K2=1/(A**2*mu)
    K3=K2*(G0+gain)
    out={"p":p,"C_bits":C/log2, "B_bits":B/log2, "mu_bits":mu/log2,
         "C_nats":C,"B_nats":B,"mu_nats":mu,"A":A,"H":H,"L":L,
         "K2_nats":K2,"K3_nats":K3,"K3_uniform_nats":K2*G0,
         "gain_in_K3_nats":gain*K2,
         "K2_bits":K2*log2**2,"K3_bits":K3*log2**3,
         "K3_uniform_bits":K2*G0*log2**3,"gain_in_K3_bits":K2*gain*log2**3,
         "dr_per_gap":mp.fdot(v,b)-H/A}
    for t in range(3):
        value=sum(v[i] for i,x in enumerate(reps) if min(sum(x),q-sum(x))==t)
        out["dP%d_per_nat"%t]=value;out["dP%d_per_bit"%t]=value*log2
    return {k:mp.nstr(value,28) for k,value in out.items()}
if __name__=="__main__":print(json.dumps([expansion(p) for p in ('.1','.125','.01','.05')],indent=2))
