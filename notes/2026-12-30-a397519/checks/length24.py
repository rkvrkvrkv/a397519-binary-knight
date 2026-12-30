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

data=json.loads(Path(__file__).with_name('length24.json').read_text())
dual={tuple(i) if type(i)==list else i:j for i,j in data['dual']}
Q=data['Q']; P=dual['one']
assert all(type(x)==int for x in dual.values()) and Q>0
def g(*key):return dual.get(key,0)

def verify_dual():
    mx=-10**50
    for a in range(129):
        for b in range(129):
            for e in [0,1]:
                err=(P if a<128 else 0)+g('word',a)+(g('f',free(a,b)) if not e else 0)
                err+=g('space',top(a),top(b),e)-g('space',bot(a),bot(b),e)
                err+=g('time',a)-g('time',b)
                err+=g('lag',int(a==128),int(b==128))-g('lag',int(b==128),e)
                if a==b==128 and e:assert err==0
                mx=max(mx,err)
    print('three-row inequalities',129**2*2,'largest residual',mx)
    assert mx<=0 and g('word',128)==0
    mx=-10**50
    for a in range(128):
        r=-g('word',a)+g('x',mid(a))
        for j in range(7):
            e=g('down',a|(1<<j),j)
            assert e<=0
            r+=e if a>>j&1 else -e
        mx=max(mx,r)
    print('one-row inequalities',128,'largest residual',mx)
    assert mx<=0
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
    assert mx<=0
    assert P*53795==Q*18708
    assert 2875508*18708>=53795*10**6
    print('verified coefficient 18708/53795')
verify_dual()

def verify_witness():
    M=data['denom']
    assert type(M)==int and M>0
    spatial=Counter();time=Counter();lag=Counter()
    words=Counter();ff=Counter();xx=Counter()
    total=0
    cu={};rows=Counter()
    for c,r in data['primal']:
        assert type(r)==int and r>0
        if c[0]=='mu':
            _,d=c
            assert d in ideals_list and d not in cu
            cu[d]=r
            ss=sites(d)
            assert len(ss).bit_count()==1
            total+=r*(len(ss).bit_length()-1)
        elif c[0]=='y':
            _,d,z,f=c
            assert d in ideals_list and z in sites(d) and f in sites(d) and z&f==z
            rows[d,z]+=r
            ff[f]-=r
        else:
            a,b,e=c
            assert 0<=a<=128 and 0<=b<=128 and e in (0,1)
            spatial[top(a),top(b),e]+=r;spatial[bot(a),bot(b),e]-=r
            time[a]+=r;time[b]-=r
            lag[int(a==128),int(b==128)]+=r;lag[int(b==128),e]-=r
            if a<128:
                words[a]+=r
                xx[mid(a)]+=r
            if not e:ff[free(a,b)]+=r
    for d,r in cu.items():
        ss=sites(d)
        assert r%len(ss)==0
        for z in ss:
            rows[d,z]-=r//len(ss)
            xx[z]-=r//len(ss)
    for c in (spatial,time,lag,rows,xx,ff):assert not any(c.values())
    assert sum(words.values())==M==sum(cu.values())
    for i in range(128):
        for j in range(7):
            assert words[i|(1<<j)]<=words[i]
    assert 53795*total==5*18708*M
    print('primal mass denominator',M,'rows',len(data['primal']),'exact optimum',Fraction(total,5*M))
ideals_list=set(ideals(5)[1:])
verify_witness()
print('Length24 PASS')
