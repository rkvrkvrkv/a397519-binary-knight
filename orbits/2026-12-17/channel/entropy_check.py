#!/usr/bin/env python3
"""Direct finite sums for both signs in the short entropy proof. No simulation."""
from fractions import Fraction as Q
from itertools import product, permutations
import math,json
import numpy as np
from scipy.special import logsumexp

def channel_table(A,b):
    W=np.array(A,dtype=float)
    W/=W.sum(axis=1,keepdims=True)
    V=np.ones((1,1))
    for _ in range(b): V=np.kron(V,W)
    M=max(1.,float(np.ptp(np.log(W),axis=0).max()))
    return V,M

def check():
    cases=[
      ('BSC',[[9,1],[1,9]],6),
      ('asymmetric',[[9,1],[2,8]],5),
      ('rank_deficient',[[9,1],[1,9],[5,5]],4),
      ('rare',[[99999,1],[2,99998]],5),
      ('three_outputs',[[8,1,1],[2,7,1],[1,3,6]],4),
    ]
    n=signs=moments=local=0
    smallest_gap=1.e20
    zeros=0
    for name,base,b in cases:
        V,M=channel_table(base,b)
        words=list(product(range(len(base)),repeat=b))
        outputs=list(product(range(len(base[0])),repeat=b))
        lookup={x:i for i,x in enumerate(words)}
        pairs=[]
        for i in range(b):
            ix,iy=np.where(np.sum(np.array(outputs)[:,None,:]!=np.array(outputs)[None,:,:],axis=2)==1)
            k=np.array(outputs)[ix,i]!=np.array(outputs)[iy,i]
            pairs.append((ix[k],iy[k]))
        B=4*math.e*M*M
        for cyclic in (False,True):
          for x in words:
            group=sorted({x[i:]+x[:i] for i in range(b)} if cyclic else set(permutations(x)))
            if x!=group[0] or len(group)<2:continue
            idx=[lookup[z] for z in group]
            pw=V[idx[0]]; L=np.log(V[idx])-np.log(pw)
            mismatch=np.array(group)!=np.array(x);dist=mismatch.sum(axis=1)
            posterior_mean=pw @ np.exp(-logsumexp(L,axis=0))
            Pc=np.max(V[idx],axis=0).sum()/len(group)
            assert posterior_mean+1.e-12>=Pc**2
            for D in (0,2,3):
                keep=(dist>D)|(dist==0)
                if sum(keep)<2:continue
                n+=1
                def data(t):
                    a=L[keep]-t*dist[keep,None]
                    Z=logsumexp(a,axis=0)
                    nu=np.exp(a-Z)
                    grad=nu.T @ mismatch[keep].astype(float)
                    return Z,grad
                Z0,_=data(0)
                # Check the pointwise Jensen inequality at every output and neighbor.
                for t in (0,0.01,0.1):
                    Z,grad=data(t)
                    for j,(ii,jj) in enumerate(pairs):
                        assert np.max(Z[ii]-Z[jj]-2*M*grad[ii,j])<1.e-11
                        local+=len(ii)
                # Sample characteristics across either sign, including zero.
                for mag in [1/(2*M),1/(12*B),1/(48*B)]:
                    Z2,_=data(2*B*mag)
                    joint=(pw @ np.exp(mag*Z2))*(pw @ np.exp(-mag*Z0))
                    assert joint <= 1+2e-12
                    if mag==1/(12*B):smallest_gap=min(smallest_gap,1-joint)
                    moments+=1
                    for sign in [-1,-.5,0,.5,1]:
                        s=sign*mag
                        Z,grad=data((s+mag)*B)
                        W=pw*np.exp(s*Z); W/=W.sum()
                        if not sign:
                            lhs=(pw @ ((Z-pw@Z)**2))/2
                            zeros+=1
                        else:
                            lhs=(s*(W@Z)-math.log(pw @ np.exp(s*Z)))/(s*s)
                            signs+=1
                        rhs=B*(W @ grad.sum(axis=1))
                        assert lhs <= rhs+1e-6, (name,lhs,rhs,s)
    return {'arithmetic':'floating-point direct sums. Moment tolerance 2e-12. Local difference tolerance 1e-11. Differential tolerance 1e-6.',
            'channel_cases':[c[0] for c in cases], 'orbit_cutoff_cases':n,
            'local_differences':local,'moment_products':moments,
            'nonzero_derivative_checks':signs,'zero_limit_checks':zeros,
            'min_slack_in_moment_bound_at_u_quarter':float(smallest_gap)}

def stabilizers():
    # All binary seeds on 1 through 5 positions, all possible mark sets, rational BSC at 1/10.
    n=0
    for b in range(1,6):
        group=list(permutations(range(b)))
        words=list(product(range(2),repeat=b))
        num=np.array([[9**sum(a==c for a,c in zip(x,y)) for y in words] for x in words],dtype='int64')
        loc={x:i for i,x in enumerate(words)}
        def act(x,g):return tuple(x[i] for i in g)
        for x in words:
            U=set(act(x,g) for g in group)
            for S in words:
                color=tuple(c if hit else -1 for c,hit in zip(x,S))
                K=[g for g in group if act(color,g)==color]
                V=set(act(x,g) for g in K)
                assert len(group)<=len(K)*math.comb(b,sum(S))*2**sum(S)
                assert len(V)*len(group)>=len(U)*len(K)
                assert all(all((not S[i]) or z[i]==x[i] for i in range(b)) for z in V)
                ids=[loc[z] for z in V]
                best=num[ids].max(axis=0)
                ntie=(num[ids]==best).sum(axis=0)
                success=Q(int(best.sum()),len(V)*10**b)
                assert success>=Q(int(num[[loc[z] for z in U]].max(axis=0).sum()),len(U)*10**b)
                acc=sum(Q(int(v),int(t)*10**b) for v,m,t in zip(num[loc[x]],best,ntie) if v==m)
                assert acc==success
                n+=1
    return {'exact_stabilizer_and_uniform_tie_tests':n}
if __name__=='__main__': print(json.dumps([check(),stabilizers()],indent=2))
