"""Count all labelled regular matrices, and compare with the certificate's mass."""
import functools,math,sys
def labelled(n,d):
    @functools.lru_cache(None)
    def count(h):
        rest=sum(i*k for i,k in enumerate(h))
        if not rest:return 1
        if any(h[i] for i in range(rest//d+1,d+1)):return 0
        def choose(i,need,t):
            if need==0:return count(tuple(t))
            if i==0:return 0
            s=0
            for q in range(min(need,h[i])+1):
                u=t.copy();u[i]-=q;u[i-1]+=q
                s+=math.comb(h[i],q)*choose(i-1,need-q,u)
            return s
        return choose(d,d,list(h))
    return count((0,)*d+(n,))
def verify(path):
    lines=open(path).read().splitlines()
    _,n,_,d,_,classes,_,seeds=lines[0].split()
    n,d,classes,seeds=map(int,(n,d,classes,seeds))
    assert lines[-1].split()[:2]==['certified',str(classes)]
    H=math.factorial(n)**2
    orders=[tuple(map(int,item.split(':'))) for item in lines[1].split()[1:]]
    if any(a<=0 or H%a for a,c in orders) or sum(c for a,c in orders)!=classes:raise ValueError('orders')
    result=sum(c*(H//a) for a,c in orders)
    total=labelled(n,d)
    print(n,d,classes,seeds,result,total,'PASS' if result==total else 'FAIL',flush=True)
    if result!=total:raise ValueError('coverage')
if __name__=='__main__':
    for p in sys.argv[1:]:verify(p)
