#!/usr/bin/env python3
"""Finite stress tests independent of the variational optimization.
Exact integer comparisons for permutations, direct floating sums for square roots.
"""
from itertools import product, permutations, combinations
from collections import Counter,defaultdict
from math import log2,comb,factorial,prod
from fractions import Fraction as F
import numpy as np
import json

def rotate(a,t,q):return ((a>>t)|(a<<(q-t)))&((1<<q)-1)
def turns(x,t,q):return tuple(rotate(a,k,q) for a,k in zip(x,t))
def uniform_type(u,q):
    return tuple(sorted(min(rotate(a,k,q) for k in range(q)) for a in u))
def ctype(u,y,q):
    return tuple(sorted(min((rotate(a,k,q),rotate(b,k,q)) for k in range(q)) for a,b in zip(u,y)))
def group_projector(omega,q,k):
    rots=list(product(range(q),repeat=k))
    lab={x:i for i,x in enumerate(omega)}
    perm=np.array([[lab[turns(x,t,q)] for x in omega] for t in rots])
    proj=np.eye(len(omega))[perm].mean(0)
    return rots,perm,proj
def check_trace(q,seed):
    k=len(seed)
    universe=list(product(range(1<<q),repeat=k))
    omega=[x for x in universe if uniform_type(x,q)==uniform_type(seed,q)]
    rots,perm,proj=group_projector(omega,q,k)
    n=len(omega)
    # Construct every type matrix directly. Lexicographic truncation checks a
    # nontrivial invariant channel; optimal type cutoff is not needed here.
    alltypes=[[ctype(x,y,q) for y in universe] for x in omega]
    sortedtypes=sorted(set(alltypes[0]))
    assert all(set(row)==set(sortedtypes) for row in alltypes)
    index={t:j for j,t in enumerate(sortedtypes)}
    ty=np.array([[index[t] for t in row] for row in alltypes])
    d=np.array([[sum((a^b).bit_count() for a,b in zip(x,y)) for y in universe] for x in omega])
    root=np.sqrt((.15**d)*(.85**(q*k-d)))
    sub=[i for i,u in enumerate(omega) if all(min(rotate(a,j,q) for j in range(q))==min(rotate(b,j,q) for j in range(q)) for a,b in zip(seed,u))]
    checks=0
    for j in range(len(sortedtypes)):
        T=ty==j
        assert np.ptp(d[T])==0
        for g in (T,T[sub]):
            assert np.ptp(g.sum(1))==0
            c=g.sum(0)
            assert np.ptp(c[c>0])==0
        checks+=1
    root[ty%3==1]=0
    norm2=(root**2).sum(1)
    assert np.ptp(norm2)<1.e-13
    L=root/np.sqrt(n*norm2[0]); A=L@L.T
    assert np.max(abs(A[perm[:,:,None],perm[:,None,:]]-A))<2.e-15
    assert np.allclose(proj@proj,proj)
    P=proj@L
    assert abs(np.linalg.norm(P@P.T,'fro')**2-np.trace(proj@A@A))<1.e-12
    # Exhaust all linear maps of one message dimension and all j-tuples of
    # messages. Use a direct product of individually shifted edge matrices.
    for j in (2,3,4):
        actual=0.
        for r in rots:
            edges=[A[:,perm[rots.index(tuple((v*c)%q for v in r))]] for c in range(q)]
            # Expansion is the sum over all q^j message assignments.
            actual+=np.trace(np.linalg.matrix_power(sum(edges),j))
        actual/=len(rots)
        aj=np.linalg.matrix_power(A,j)
        exact=q**(j-1)*np.trace(aj)+(q**j-q**(j-1))*np.trace(aj@proj)
        assert abs(actual-exact)<2.e-10
    return dict(q=q,k=k,seed=list(seed),inputs=n,outputs=len(universe),types=checks,
                maps=len(rots),trace2=np.trace(A@A),projected=np.trace(proj@A@A))

def label_swap():
    # 3-bit cyclic labels are weight classes. Enumerate all 4096 possible
    # outputs and all 24 permutations of four distinct mixture labels.
    m=4; b=3
    labels=[[x for x in range(8) if x.bit_count()==k] for k in range(4)]
    outputs=list(product(range(8),repeat=m))
    trans=list(combinations(range(m),2))
    ans=[]
    for a,h in [(1,10),(1,8),(2,9),(1,3)]:
        # All probabilities have common denominator 3 h^3. Python integers.
        den=3*h**b
        P=[[sum(a**((x^y).bit_count())*(h-a)**(b-(x^y).bit_count()) for x in g)*(3//len(g)) for y in range(8)] for g in labels]
        assert all(sum(v)==den for v in P)
        floats=np.array(P,dtype=float)/den
        Z=np.sqrt(floats)@np.sqrt(floats).T
        np.fill_diagonal(Z,0)
        U=np.sum(Z**2)*.5
        pr=mean=second=0
        sw=[0]*len(trans);both=Counter()
        success=F(0);perms=list(permutations(range(m)))
        for y in outputs:
            wt=prod(P[i][t] for i,t in enumerate(y))
            bad=[k for k,(i,j) in enumerate(trans) if P[i][y[j]]*P[j][y[i]]>=P[i][y[i]]*P[j][y[j]]]
            pr+=wt*(len(bad)>0);mean+=wt*len(bad);second+=wt*len(bad)**2
            for k in bad:sw[k]+=wt
            for j,k in combinations(bad,2):both[(j,k)]+=wt
            ll=[prod(P[i][y[v[i]]] for i in range(m)) for v in perms]
            if wt==max(ll):success+=F(wt,ll.count(wt))
        size=den**m
        for n,(i,j) in enumerate(trans):
            assert sw[n]/size <= Z[i,j]**2+1.e-12
            for r in range(n):
                k,l=trans[r]
                ix={i,j}&{k,l}
                if ix:
                    u,v={i,j}^{k,l}
                    assert both[(r,n)]/size<=Z[i,j]*Z[k,l]*Z[u,v]+1.e-12
                else: assert both[(r,n)]*size==sw[r]*sw[n]
        assert 2*(size-success)>=pr
        assert 0<mean*mean<=pr*second
        assert second/size-(mean/size)**2 <= mean/size+(2*U)**1.5+1.e-12
        # For c independent disjoint copies compare exact product success.
        for c in (1,2,3,7):
            assert (success/size)**c<=F(2*size-pr,2*size)**c
        ans.append(dict(p=a/h,outputs=len(outputs),permutations=len(perms),U=U,
                        swap=pr/size,success=float(success/size),expected=mean/size,
                        second_moment=second/size))
    return ans
def short_overlap():
    # Enumerate intersections of strict ML regions of distinct cyclic labels.
    # Check the summed disjoint-pair estimate before asymptotic tilting.
    trials=disjoint=0
    for b in range(2,8):
        d=1<<b
        labels={}
        for x in range(d):
            v=sorted(set(rotate(x,j,b) for j in range(b)))
            labels[v[0]]=v
        H=np.array([[(x^y).bit_count() for y in range(d)] for x in range(d)])
        W=.1**H*.9**(b-H)
        for g,h in combinations(labels.values(),2):
            b1=H[g,:]; b2=H[h,:]
            ok1=(b1==b1.min(0))&((b1==b1.min(0)).sum(0)==1)
            ok2=(b2==b2.min(0))&((b2==b2.min(0)).sum(0)==1)
            factors=ok1[:,None,:]&ok2[None,:,:]
            assert np.max(factors.sum((0,1)))<=1
            L=np.sqrt(W[g,None,:]*W[None,h,:])
            assert np.allclose(L.sum(-1),.6**H[np.ix_(g,h)])
            mixture=np.sqrt(W[g].mean(0)*W[h].mean(0)).sum()
            assert (L*factors).sum()/np.sqrt(len(g)*len(h))<=mixture+1.e-11
            n=Counter(H[np.ix_(g,h)].ravel())
            assert all(v>=max(len(g),len(h)) for v in n.values())
            disjoint+=len(g)*len(h)
            trials+=1
    return dict(label_pairs=trials,word_pairs=disjoint)
def centers():
    cnt=0
    for b in range(2,61):
        for r in range(1,(b-1)//2+1):
            for d in range(1,2*r+1):
                both=sum(comb(d,j)*comb(b-d,k) for j in range(d+1)
                         for k in range(max(0,min(r-max(j,d-j),b-d)+1)))
                bound=2**d*sum(comb(b-d,k) for k in range((2*r-d)//2+1))
                assert both<=bound
                cnt+=1
    return cnt
if __name__=="__main__":
    if not __debug__:raise SystemExit("Never use -O")
    print(json.dumps(dict(trace=[check_trace(*a) for a in
        [(2,(0,1,1)),(3,(1,1)),(3,(0,3)),(5,(1,)),(5,(0,3)),(5,(1,3))]],
        swap=label_swap(),strict_regions=short_overlap(),center_tests=centers()),indent=2))
