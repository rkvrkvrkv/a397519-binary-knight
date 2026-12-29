from lcm_weighted import combine as blocks
from combine import combine
from fractions import Fraction as Q
import itertools

for ns in ([2],[5,7,8,9,11,13],[7,2,6,9,4],[12,3,7,2]):
    for w in (False,True):
        A=combine(ns,w)
        B=blocks(ns,w)
        assert A['absolute_sum']==B['absolute_sum'] and B['rank']==A['R']
        d=len(A['matrix'])
        C=[[Q(0)]*d for i in range(d)]
        C[1][1]=Q(1)
        for g,b in enumerate(B['blocks']):
            ids=[0,1]+[4*g+i+2 for i in range(4)]
            for i,j in itertools.product(range(6),repeat=2):
                C[ids[i]][ids[j]]+=b['matrix'][i][j]
        assert A['matrix']==C
print("PASS")
