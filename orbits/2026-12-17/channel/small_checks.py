#!/usr/bin/env python3
"""Small finite checks, distinct from a verification of the asymptotic proofs."""
from collections import Counter
from fractions import Fraction as F
from itertools import combinations, combinations_with_replacement as multisets, product, permutations
from math import factorial, prod, log, isclose, comb
from functools import lru_cache
import json
import numpy as np
from scipy.optimize import linprog
from scipy.special import xlogy
from scipy.optimize import brentq

def kron(W,b):
    U=np.array([[1]],dtype=np.int64)
    for _ in range(b): U=np.kron(U,W)
    return U

def word_orbits(d,b,mode):
    words=list(product(range(d),repeat=b))
    lookup={x:i for i,x in enumerate(words)}
    acts=[tuple(range(b))]
    if mode=="cyclic": acts=[tuple((j+i)%b for i in range(b)) for j in range(b)]
    if mode=="symmetric": acts=list(permutations(range(b)))
    orbs=sorted({tuple(sorted({lookup[tuple(x[j] for j in a)] for a in acts})) for x in words})
    assert sum(map(len,orbs))==d**b
    return orbs

def fractional_mass(num,den,qn,qd,vol):
    # sort exactly by likelihood / reference. No log-space inequalities here.
    if vol>=1: return F(1)
    test=sorted(((F(int(w),den),F(int(q),qd)) for w,q in zip(num,qn)),
                key=lambda t:t[0]/t[1],reverse=True)
    out=F(0)
    for w,q in test:
        u=min(vol,q);out+=w*u/q;vol-=u
        if vol==0:break
    return out

def exp_lower(x):
    return sum(x**i/factorial(i) for i in range(75))

def row_test():
    cases={
        'BSC':([[9,1],[1,9]],[1,1]),
        'asymmetric':([[6,1],[2,5]],[4,3]),
        'Z':([[4,0],[1,3]],[3,2]),
        'BEC':([[3,0,2],[0,3,2]],[3,3,4]),
        'typewriter3':([[1,1,0],[0,1,1],[1,0,1]],[1,1,1]),
        'deficient':([[3,1],[1,3],[2,2]],[1,1]),
        'cycle4':([[1,1,0,0],[0,1,1,0],[0,0,1,1],[1,0,0,1]],[1,1,1,1]),
    }
    nr=Counter(); tight=F(1<<32); arg=None
    trials=(F(1,20),F(1,4),F(1,2),F(3,4),F(1),F(5,4),F(2))
    for name,(ww,q) in cases.items():
        W=np.array(ww,dtype=np.int64); d,y=W.shape; den=int(W[0].sum())
        assert np.all(W.sum(axis=1)==den)
        for b in [1,2,3]:
          row=kron(W,b); qn=kron(np.array([q],dtype=np.int64),b)[0]
          for m in [1,2,3,4]:
            if (d*y)**(b*m)>1400000:continue
            full=kron(W,b*m)
            for mode in {1:["trivial"],2:["trivial","symmetric"],3:["trivial","cyclic","symmetric"]}[b]:
                orbs=word_orbits(d,b,mode); sizes=list(map(len,orbs))
                expvals={u:exp_lower(m*u) for u in trials}
                @lru_cache(None)
                def test(i,c,u):
                    return fractional_mass(row[orbs[i][0]],den**b,qn,sum(q)**b,F(c,m*sizes[i])/u)
                for labels in multisets(range(len(orbs)),m):
                    cnt=Counter(labels); ids=[]
                    for order in set(permutations(labels)):
                        for seq in product(*(orbs[i] for i in order)):
                            ids.append(sum(j*d**(k*b) for k,j in enumerate(seq)))
                    card=(factorial(m)*prod(sizes[i]**c for i,c in cnt.items()))//prod(factorial(c) for c in cnt.values())
                    assert len(ids)==len(set(ids))==card
                    pc=F(int(np.max(full[ids],axis=0).sum()),(den**(b*m))*card)
                    for u in trials:
                        bound=expvals[u]*prod(test(i,c,u)**c for i,c in cnt.items())
                        assert pc<=bound,(name,mode,b,m,labels,u,pc,bound)
                        nr[name]+=1
                        if bound/pc<tight:
                            tight=bound/pc;arg=[name,b,m,mode,list(labels),str(u)]
    return {'exact_inequalities':sum(nr.values()),'by_channel':dict(nr),
            'array_count':sum(nr.values())//len(trials),'rational_exp_lower_terms':75,
            'smallest_bound_to_success':float(tight),'case':arg}

def newton():
    n=0
    for b in range(1,9):
        # Full check via permutation invariance of the expression, including repeats.
        for x in multisets(range(-4,5),b):
            p1,p2,p3,p4=(sum(v**j for v in x) for j in range(1,5))
            e4=sum(prod(z) for z in combinations(x,4))
            t=p1*p1-p2
            assert 24*e4==t*t-4*p2*t-2*p2*p2+8*p1*p3-6*p4
            n+=1
    return {'integer_multisets':n,'ordered_vectors_by_symmetry':sum(9**b for b in range(1,9))}

def gluing():
    # Two different decompositions of the same output law into flat pairwise-intersecting rows.
    # Conditional on a single shared hidden bit, coordinates are independent.
    sets=[[tuple(sorted((i+j)%5 for j in base)) for i in range(5)] for base in [(0,1,2),(0,1,3)]]
    assert len(set(sum(sets,[])))==10
    u=[1,2,4,8,-15]
    mu=[[F(sum(u[j] for j in block),3) for block in family] for family in sets]
    assert all(a!=0 for v in mu for a in v) and sum(u)==0
    assert all(Counter(j for tri in fam for j in tri)=={j:3 for j in range(5)} for fam in sets)
    vals=[]
    for b in range(2,7):
        # Exact conditional moments of T, averaged over the two components.
        first=F(0);sec=F(0)
        for fam in mu:
            integers=[int(v*3) for v in fam]
            raw=[sum(x)**2-sum(z*z for z in x) for x in product(integers,repeat=b)]
            first+=F(sum(raw),2*5**b*9*b)
            sec+=F(sum(t*t for t in raw),2*5**b*(9*b)**2)
        exact=sum((sum(z*z for z in fam)/5)**2 for fam in mu)*F(b-1,b)
        assert first==0 and sec==exact and sec>0
        vals.append([b,str(sec)])
    return {'mixed_input_law_output_product':True,'exact_second_moments':vals}

def exact_post():
    # posterior transition matrix under an erasure mask, computed in rational arithmetic.
    nr=0; dcheck=0; detail=[]
    for name,ww in [('Z',[[4,0],[1,3]]),('BSC',[[4,1],[1,4]]),
                    ('typewriter3',[[1,1,0],[0,1,1],[1,0,1]]),
                    ('BEC',[[3,0,2],[0,3,2]])]:
        W=np.array(ww,dtype=np.int64)
        d,y=W.shape; den=int(W[0].sum())
        for b in [2,3]:
            orbs=word_orbits(d,b,'cyclic'); k=len(orbs)
            words=list(product(range(d),repeat=b))
            out=list(product(range(y),repeat=b))
            U=kron(W,b)
            ref=np.ones(y)/y
            def kl(prob):
                return float(np.sum(xlogy(prob,prob*len(prob))))
            unmasked=[kl(U[list(O)].mean(axis=0)/den**b) for O in orbs]
            for num in [1,2,3]:
                aug=np.c_[(4-num)*W,np.full(d,num*den,dtype=np.int64)]
                M=kron(aug,b)
                fm=[[F(int(v),(den*4)**b*len(O)) for v in M[list(O)].sum(axis=0)] for O in orbs]
                mass=[sum(col) for col in zip(*fm)]
                mat=[[sum((a*b1/s for a,b1,s in zip(fm[i],fm[j],mass) if s),F(0)) for j in range(k)] for i in range(k)]
                assert all(sum(r)==1 for r in mat)
                assert all(mat[i][j]==mat[j][i] for i in range(k) for j in range(k))
                # A candidate hidden row can always be completed to a common output.
                for a in range(d):
                  for z in range(d):
                    shared=sum(int(W[a,j]) for j in range(y) if W[z,j]>0)
                    assert shared>=int(W[W>0].min())
                qm=np.array([1.0])
                for _ in range(b):qm=np.kron(qm,np.r_[(1-num/4)*ref,num/4])
                for i,O in enumerate(orbs):
                    p=M[list(O)].mean(axis=0)/(den*4)**b
                    D=np.sum(xlogy(p,p/qm))
                    assert D<=(1-num/4)*unmasked[i]+1e-12
                    dcheck+=1
                off=sum(mat[i][j]**2 for i in range(k) for j in range(k) if i!=j)
                diagonal=sum(mat[i][i] for i in range(k))/k
                nr+=1
                detail.append([name,b,num/4,k,float(diagonal),float(off)])
    return {'exact_symmetric_stochastic_matrices':nr,'KL_checks_float_tol_1e-12':dcheck,
            'columns':['channel','b','erasure','k','collision_probability','off_diagonal_square_sum'],'cases':detail}

def dispersion():
    # LP on the output constraint, solving only over active rows. Values here are numerical illustrations.
    C=log(1.5)
    r=brentq(lambda p:p*log(2*p)+(1-p)*log(2*(1-p))-C,0.51,1-1e-8,xtol=1e-15)
    flat=np.array([[0.25 if j//2 in (i,(i+1)%3) else 0 for j in range(6)] for i in range(3)])
    bias=np.tile([(1-r)/3,r/3],3)
    res={}
    for name,M in [('flat',flat),('exotic',np.vstack([flat,bias])),('mixed',np.vstack([flat,bias,bias[::-1]]))]:
        q=np.ones(6)/6
        ll=np.log(np.where(M>0,M/q,1))
        d=(M*ll).sum(axis=1);v=(M*(ll-C)**2).sum(axis=1)
        assert max(abs(d-C))<1e-12
        overlaps=np.minimum(M[:,None,:],M[None,:,:]).sum(axis=2)
        assert overlaps.min()>0
        def extreme(c):
            p=linprog(c,A_eq=M.T,b_eq=q,bounds=(0,None),method='highs')
            assert p.success
            return p.fun
        mn,mx=extreme(v),-extreme(-v)
        assert mn<1e-10 and (mx>0.1 if name=='mixed' else mx<1e-10)
        res[name]={'C_nats':C,'Vmin':float(mn),'Vmax':float(mx),'highest_active_variance':float(max(v)),
                   'smallest_overlap':float(overlaps.min()),'max_extra_mass':float(-extreme(np.array([0]*3+[-1]*(len(M)-3))))}
    return {'bias':r,'numerical_tol':1e-10,'regimes':res}

if __name__=='__main__':
    print(json.dumps({'row_test':row_test(),'Newton':newton(),'correlated_flat':gluing(),
                      'posterior':exact_post(),'dispersion':dispersion()},indent=2))
