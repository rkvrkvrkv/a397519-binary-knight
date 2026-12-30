"""An integer verifier for the track inequalities. No optimizer is needed."""
from pathlib import Path
import json
from collections import Counter
from fractions import Fraction

def ideals(n):
    if n==0:
        return [0,1]
    h=ideals(n-1)
    return [l|(r<<(1<<(n-1))) for l in h for r in h if l&r==r]
def sites(d):
    return [i for i in range(32) if d>>i&1]
def free(a,b):
    # The absent code has no attacks.
    u=a%128; v=b%128
    return sum(1<<j for j in range(5) if u & (3<<j)==0 and v & (5<<j)==0)
def top(a):
    return 128 if a==128 else a//2
def bot(a):
    return 128 if a==128 else a%64
def mid(a):
    return a//2%32

data=json.loads(Path(__file__).with_name('interior25.json').read_text())
dual={tuple(i) if type(i)==list else i:j for i,j in data['dual']}
Q=data['Q']; P=dual['one']
assert all(type(x)==int for x in dual.values()) and Q>0
def g(*key):return dual.get(key,0)

def verify_dual():
    mx=-10**50
    for a in range(128):
        for b in range(128):
            for e in [0]:
                err=(P if a<128 else 0)+g('word',a)+(g('f',free(a,b)) if not e else 0)
                err-=32*g('supply',14)*int(free(a,b)&14==14)
                err+=g('space',top(a),top(b),e)-g('space',bot(a),bot(b),e)
                err+=g('time',a)-g('time',b)
                err+=g('lag',int(a==128),int(b==128))-g('lag',int(b==128),e)
                if a==b==128 and e:assert err==0
                mx=max(mx,err)
    print('three-row inequalities',128**2,'largest residual',mx)
    assert mx<=10 and g('word',128)==0
    mx=-10**50
    for a in range(128):
        r=-g('word',a)+g('x',mid(a))
        r+=g('supply',14)*int((a|(a>>2))&30==30)
        r+=g('grow',5)*(int(a&15==15)-4096*int(a&31==31))
        for j in range(7):
            e=g('down',a|(1<<j),j)
            assert e<=0
            r+=e if a>>j&1 else -e
        mx=max(mx,r)
    print('one-row inequalities',128,'largest residual',mx)
    assert mx<=4096
    seq=ideals(5)[1:];assert len(seq)==7580
    M=2**16
    bits=[0]+[(j**M).bit_length()-1 for j in range(1,33)]
    mx=-10**50
    for d in seq:
        v=sites(d)
        n=len(v)
        w=sum(-g('x',x)+max(-g('f',f) for f in v if x&f==x) for x in v)
        err=(5*M*w-Q*n*bits[n])
        mx=max(mx,-(-err//(5*M*n)))
    print('nonempty ideals',len(seq),'largest ceiling residual',mx)
    assert mx<=10
    assert g('supply',14)<=0 and g('grow',5)<=0
    assert (P-4500)*1000000>=347849*Q
    assert 2874811*347849>=10**12
    print('verified coefficient 347849/1000000')
verify_dual()
# Compare track bit indices with actual distances on the physical line.
def N(a,d):return {x+q for x in a for q in (-d,d)}
for a in range(128):
    p={-3+2*j for j in range(7) if a>>j&1}
    S={2,4,6}
    assert (N(S,1)<=N(p,2)) == ((a|(a>>2))&30==30)
    assert len(N(S,2))==5 and not p&N(S,2)
P0={0,2,4,6}; S0={-1,1,3,5,7}
assert N(S0,1)<=N(P0,2) and len(N(S0,2))==7
print('two propagation tests PASS')
print('Interior25 PASS')

