"""Fresh finite checks. No import from Orbit-Research and no group tables.
Run with Python 3, NumPy and SciPy. All graphs use labeled parts of size three.
"""
from itertools import product, permutations
from collections import defaultdict, Counter
from math import comb, factorial
import numpy as np
from scipy.sparse import csr_matrix
from scipy.sparse.csgraph import maximum_bipartite_matching

def matching(A):
    return int(np.count_nonzero(maximum_bipartite_matching(csr_matrix(A))>=0))

def necklaces(w):
    todo=set(range(3**w))
    classes=defaultdict(list)
    while todo:
        x=min(todo)
        cl=[x]
        v=x//3+(x%3)*3**(w-1)
        while v!=x:
            cl.append(v)
            v=v//3+(v%3)*3**(w-1)
        todo.difference_update(cl)
        classes[len(cl)].append(cl)
    return {period:np.asarray(group) for period,group in classes.items()}

def cyclic():
    values={}
    for b in range(1,6):
        w=np.asarray(list(product(range(3),repeat=b)),dtype=np.int16)
        req=np.zeros((len(w),len(w)),dtype=np.int16)
        for col in w.T:
            req |= 1 << (3*col[:,None]+col[None,:])
        cl=necklaces(b)
        for mask in range(1,512):
            has=(req&mask)==req
            values[b,mask]=matching(has)
            # Shift-equivariance forces matched word necklaces to have equal periods.
            # Test all possible relative phases of each such pair.
            total=0
            for period,c in cl.items():
                a=has[c[:,0,None,None],c[None,:,:]].any(axis=2)
                num=matching(a)
                total+=period*num
                d=sum(j*k for j,k in values.get(('cycles',mask),{}).items() if period%j==0 and j<period)
                assert period*num+d==values[period,mask], (b,mask,period,num,d)
                values.setdefault(('cycles',mask),{})[period]=num
            assert total==values[b,mask],(b,mask,total,values[b,mask])
        print(f'Cyclic matching: b={b}, 511 supports, equality and period counts passed.')
    return values

def all_transitive(n):
    perm=list(permutations(range(n)))
    pid={p:i for i,p in enumerate(perm)}
    mul=[[pid[tuple(p[j] for j in q)] for q in perm] for p in perm]
    sub={frozenset({0}):()}
    todo=list(sub)
    while todo:
        S=todo.pop()
        if len(set(perm[g][0] for g in S))==n:
            yield [perm[i] for i in S]
        # All subgroups by successive adjoining of one element, including conjugates.
        for h in range(1,len(perm)):
            if h in S: continue
            gens=sub[S]+(h,)
            A=set(S)
            Q=[h]
            while Q:
                x=Q.pop()
                if x in A: continue
                A.add(x)
                for g in gens:
                    if mul[g][x] not in A: Q.append(mul[g][x])
                    if mul[x][g] not in A: Q.append(mul[x][g])
            A=frozenset(A)
            if A not in sub:
                sub[A]=gens
                todo.append(A)

def transitive(values):
    totals=[0,1,1,2,9,20]
    for n in range(2,6):
        words=list(product(range(3),repeat=n))
        mx=[0]*512
        cnt=0
        for H in all_transitive(n):
            cnt+=1
            buckets=defaultdict(list)
            for x in words:
                stab=tuple(i for i,g in enumerate(H) if all(x[j]==x[g[j]] for j in range(n)))
                buckets[stab].append(x)
            for stab,group in buckets.items():
                size=len(H)//len(stab)
                for x,y in product(group,repeat=2):
                    mask=0
                    for a,b in zip(x,y): mask|=1<<(3*a+b)
                    mx[mask]=max(mx[mask],size)
        assert cnt==totals[n], (n,cnt)
        for k in range(9):
            for mask in range(1,512):
                if mask>>k&1: mx[mask]=max(mx[mask],mx[mask^(1<<k)])
        for mask in range(1,512):
            r=values[1,mask]
            m0=min(sum(any((mask>>(3*i+j))&1 for j in range(3)) for i in range(3)),
                   sum(any((mask>>(3*i+j))&1 for i in range(3)) for j in range(3)))
            assert mx[mask]<=values[n,mask]
            if n in [2,3,5]:
                q,s=divmod(n,r)
                pred=factorial(n)//(factorial(q+1)**s*factorial(q)**(r-s))
                if n==5 and r==2 and m0==3: pred=20
                assert mx[mask]==pred,(n,mask,r,pred,mx[mask])
        star=1+2+4+8+64
        assert mx[star]==[0,1,2,3,12,20][n]
        print('n=%d, %d labeled transitive groups, 511 supports, T distribution %s'%(n,cnt,dict(sorted(Counter(mx[1:]).items()))))
    print('All checks passed: 2555 cyclic comparisons, 1533 prime comparisons.')
if __name__=='__main__':
    assert __debug__
    transitive(cyclic())
