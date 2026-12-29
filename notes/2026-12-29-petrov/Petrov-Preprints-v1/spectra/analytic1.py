from itertools import permutations,product
from Certificate import load,key
def states(j,p):
 return {''.join(str(k)for k in sorted(p[i]for i in w))for w in load('choles')[j][0]}
A=states(0,[0,1,2,4,3,7,6,5,9,8])
B=states(1,list(range(10)))
assert B-A=={'047','258'}and A-B=={'457','578'} and '157' in B&A
for x,y,z in product(permutations('47'),permutations('58'),permutations('57')):
 c=[''.join(t)for t in zip(y[:1]+z[:1],x[:1]+y[1:],x[1:]+z[1:])]
 T=[list(y[:1]+z[:1]),list(x[:1]+y[1:]),list(x[1:]+z[1:])]
 assert any(set(w)==set('457') and set(u)==set('578')for w,u in (zip(*v)for v in product(*(permutations(a)for a in T))))
print('eight configurations passed')
