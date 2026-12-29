"""Independent finite checks for the sparse support argument. Standard Python."""
from itertools import combinations, product
from collections import Counter
if not __debug__: raise RuntimeError('Assertions required')
# A connected component without a winning edge must have minimum
# degree three and at least twice as many edges as tree edges.
def shapes():
    for m in range(3,5):
        for n in range(m,9-m):
            e=list(product(range(m),range(n)))
            for k in range(2*(m+n-1),min(14,len(e))+1):
                for miss in combinations(e,len(e)-k):
                    g=set(e)-set(miss)
                    if min(Counter(i for i,j in g)[a] for a in range(m))<3:continue
                    if min(Counter(j for i,j in g)[b] for b in range(n))<3:continue
                    yield (m,n,k)
assert Counter(shapes())=={(3,4,12):1,(4,4,14):72}
print('labelled supports up to exchange of sides',Counter(shapes()))
def tree(g):
    marked={0}
    while True:
        t=marked | {i for i,j in g if j+4 in marked}|{4+j for i,j in g if i in marked}
        if t==marked:return len(marked)==8
        marked=t
E=[(i,j) for i in range(4) for j in range(4) if not i==j<2]
trees=Counter()
for g in combinations(E,7):
    if tree(g):
        a=sum(i<2 and j<2 for i,j in g)
        c=sum(i>=2 and j>=2 for i,j in g)
        trees[a,7-a-c,c]+=1
print('tree polynomial exponents (a,b,c) and coefficients',sorted(trees.items()))
def F(a,b,c):return 32*b*b*(a+b)*(b+c)**2*(a*b+2*a*c+2*b*c)
# Homogeneous polynomials of degree 7. Evaluate at b=1 on 8x8 grid.
for a,c in product(range(8),repeat=2):
    assert F(a,1,c)==sum(n*a**i*c**k for (i,j,k),n in trees.items())
    da=sum((i-1)*n*a**i*c**k for (i,j,k),n in trees.items())
    dc=sum((k-2)*n*a**i*c**k for (i,j,k),n in trees.items())
    assert da==32*(1+c)**2*(a*a*(1+2*c)-2*c)
    assert dc==-64*(a+1)*(1+c)*(a*(1+c-c*c)+c-c*c)
    assert (c*c-c)**2*(1+2*c)-2*c*(1+c-c*c)**2==c*(c**3+2*c*c-3*c-2)
assert all(c**3+2*c*c-3*c-2 for c in (-2,-1,1,2))
print('exact integer identities and rational-root test passed')

