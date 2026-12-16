#!/usr/bin/env python3
"""Independent stationarity check of Eqs. (1),(14), with no asymptotic formula in the solver.
All internal units nats. NumPy/SciPy. Double precision. Local solutions only.
"""
import numpy as np
from scipy.optimize import brentq, root
import json
from itertools import product
q=5
words=list(product([0,1],repeat=q))
rot=lambda x,t:x[t:]+x[:t]
orbits=sorted({min(rot(x,t) for t in range(q)) for x in words})
idx=np.array([orbits.index(min(rot(x,t) for t in range(q))) for x in words])
tab=np.array([idx==i for i in range(len(orbits))], float)
rho=tab.sum(1)/2**q
avg=tab.T@(tab/tab.sum(1)[:,None])
dists=np.sum(np.array(orbits)[:,None,:]!=np.array(words)[None,:,:],axis=2)
L2=np.log(2)
weights=np.array([min(sum(x),q-sum(x)) for x in orbits])
groupby=np.array([weights==t for t in range(3)],float)
def div(a,b):
    # KL via relative perturbations for improved cancellation near equality.
    h=(a-b)/b
    return np.sum(b*((1+h)*np.log1p(h)-h),-1)
def normalize(x):
    return x/x.sum(-1,keepdims=True)
def solve(p,gap,biased=True):
    C=L2+p*np.log(p)+(1-p)*np.log1p(-p)
    R=C-gap*L2
    W=p**dists*(1-p)**(q-dists)
    def stationarity(P,save=False):
        def F(t, allvalues=False):
            # I + (1+eta_F) d,  t=1/(2+eta_F)
            assert 0<=t<.5
            y=P@(W@avg)
            tilt=W**(1-t)
            for _ in range(150):
                V=normalize(tilt*y[None,:]**t)
                nxt=P@(V@avg)
                if np.max(abs(nxt-y))<3.e-16:break
                y=nxt
            else:raise ArithmeticError("fixed point F")
            dd=div(V,W)/q
            II=div(V,y)/q
            J=P@(II+dd)
            if allvalues:return J,P@dd,II+(1/t-1)*dd
            return J-R
        aF=brentq(F,0.,.2,xtol=1.e-16,rtol=1.e-15)
        phi,u,gF=F(aF,True)
        etaF=1/aF-2
        assert abs(phi-R)<1.e-13
        def G(t, allvalues=False):
            # J + eta_G d,  t=1/(1+eta_G)
            twist=W**(1-t)
            z=normalize((twist@avg)**(1/(1-t)))
            V=normalize(twist*z**t)
            assert np.max(abs(z-V@avg))<2.e-15
            dd=div(V,W)/q
            if allvalues:
                JJ=div(V,z)/q
                return P@JJ,P@dd,JJ+(1/t-1)*dd
            return P@dd-u
        aG=brentq(G,0.,.5,xtol=1.e-16,rtol=1.e-15)
        g,v,gG=G(aG,True)
        etaG=1/aG-1
        assert abs(u-v)<1.e-13 and etaG>0 and etaF>0
        # F_u=-eta_F, G_u=-eta_G, F(P,u(P))=R.
        gp=gF/etaF
        grad=gp/u+(gG-etaG*gp)/(R-g)
        grad=grad-grad[-1]
        if save:
            return dict(gap_bits=gap,F_nats=phi,G_nats=g,s2=u,
                        min_P=float(P.min()),shape_distribution=P.tolist(),
                        Xi=u/(R-g),Xi_over_gap2=u/(R-g)/gap**2,
                        shape_slope=(groupby@(P-rho)/gap).tolist(),
                        stationarity_residual=float(abs(grad).max()))
        return grad[:-1]
    if biased:
        def from_logits(v):
            return normalize(rho*np.exp(np.r_[v,0]))
        res=root(lambda t:stationarity(from_logits(t)),np.zeros(7),tol=2.e-9)
        P=from_logits(res.x)
    else:
        P=rho
    result=stationarity(P,True)
    if biased:
        assert result["stationarity_residual"]<1.e-7
        assert max(np.ptp(P[weights==t]) for t in range(3))<1.e-8
        # Check curvature in independent affine coordinates.
        T=np.vstack([np.eye(7),-np.ones(7)])
        h=1.e-6
        H=np.array([(stationarity(P+h*t)-stationarity(P-h*t))/(2*h) for t in T.T])
        assert np.max(abs(H-H.T))/abs(H).max()<2.e-6
        result['max_eigenvalue']=np.linalg.eigvalsh((H+H.T)/2)[-1]
        assert result['max_eigenvalue'] < 0
    return result
def run():
    data=[]
    for gap in (.01,.005,.002,.001,.0005,.0002,.0001,.00005,.00002):
        a,b=solve(.1,gap,True),solve(.1,gap,False)
        gain=(a['Xi']-b['Xi'])/gap**3
        assert gain>0
        data.append({"optimized":a,"fair":b,"cubic_gain":gain})
    # Estimate coefficients independently by extrapolation first.
    z=data[-5:]
    d=np.array([e["optimized"]["gap_bits"] for e in z])
    def fit(vals):
        return np.polynomial.polynomial.polyfit(d,vals,2)[:2].tolist()
    results={name:fit([e[name]["Xi_over_gap2"] for e in z]) for name in ("optimized","fair")}
    results['shapes']=[fit([e['optimized']['shape_slope'][j] for e in z])[0] for j in range(3)]
    with open("expansion.json") as f:known=json.load(f)[0]
    for name,key in [("optimized","K3_bits"),("fair","K3_uniform_bits")]:
        assert abs(results[name][0]-float(known["K2_bits"]))<3.e-8
        assert abs(results[name][1]-float(known[key]))<.003
    for j in range(3):
        assert abs(results["shapes"][j]-float(known["dP%d_per_bit"%j]))<.00003
    print(json.dumps({"local_only":True,"extrapolation":results,"examples":data},indent=2))
if __name__=="__main__":
    if not __debug__:raise SystemExit("Use Python without -O")
    run()
