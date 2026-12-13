from products import *
from random import Random
from math import comb, log, exp, sqrt, pi
rng=Random(519)

def brute(E):
    from collections import defaultdict
    adj=defaultdict(list)
    for x,y in E:adj[x].append(y)
    match={}
    def aug(x,seen):
        for y in adj[x]:
            if y not in seen:
                seen.add(y)
                if y not in match or aug(match[y],seen):
                    match[y]=x;return True
        return False
    return sum(aug(x,set()) for x in adj)

def graphs(a,b):
    e=list(product(range(a),range(b)))
    for m in range(1,1<<len(e)):
        yield tuple(x for j,x in enumerate(e) if m>>j&1)

def check(C,E,ids):
    seen=[set(),set()]
    n=0
    for i in ids:
        x,y=C.encode(i)
        assert len(x)==len(y) and all(t in E for t in zip(x,y))
        for j,z in enumerate([x,y]):
            assert z not in seen[j] and C.decode(z,j)==i
            seen[j].add(z)
        n+=1
    return n

def tests():
    g=m=r=0
    for E in graphs(3,3):
        g+=1
        for n in (1,2,3):
            C=Exact(E,n)
            assert C.size==brute(power(E,n))
            r+=check(C,E,range(C.size));m+=1
    print('3x3 nonempty supports',g,'powers checked',m,'messages',r)
    m=0
    for E in graphs(2,3):
        for F in graphs(3,2):
            e=[((x,z),(y,w)) for x,y in E for z,w in F]
            assert brute(e)==sum(min(A.a*B.a,A.b*B.b) for A in split(E) for B in split(F))
            m+=1
    print('different ordered factors 2x3 by 3x2',m)
    # Check decompositions with genuinely sparse rectangular cells and cross edges.
    A=[(0,0),(1,0),(1,1),(2,1)]
    E=A+[(3+y,2+x) for x,y in A]+[(3,0),(4,1)]
    B=[(0,0),(1,0),(1,1),(2,1),(3,2),(4,2),(4,3),(5,3),(5,4),(6,4),(3,0)]
    for F in (E,B):
        for n in (1,2,3):
            C=Exact(F,n)
            assert C.size==brute(power(F,n))
            print('sparse',[(a.a,a.b) for a in C.C],n,check(C,F,range(C.size)))
    # Force the strict case with nonintegral factors in both directions.
    up=Cell(A);down=Cell([(0,0),(0,1),(1,1),(1,2),(2,2),(2,3)])
    special=[up]*2+[down]*3
    for cells in [special,[up]*3+[up.flip()]*5,[up,up.flip()]*12]:
        portlist=plan(cells)
        ports=[Port(cells,*p) for p in portlist]
        for _ in range(450):
            x=[rng.choice(c.x) for c in cells];y=x.copy();t=0
            for p in ports:t=p.transfer(y,t,False)
            assert not t and all((v,w) in c.E for v,w,c in zip(x,y,cells))
            z=y.copy()
            for p in ports[::-1]:t=p.transfer(z,t,True)
            assert z==x and t==0
        print('rational cells',len(cells),'max grouped width',max(len(I) for I,s,t in portlist),'450 random round trips')
    # Very long products with unequal or equal dimensions.
    star=[(0,0),(1,0),(2,1),(2,2),(2,0)]
    for n in (2,3,6,8,50,128):
        C=Exact(star,n)
        a=sum(comb(n,j)*2**min(j,n-j) for j in range(n+1))
        assert C.size==a
        cnt=check(C,star,sorted(set(rng.randrange(C.size) for _ in range(30))))
        print('double star n',n,'size',C.size,'sample',cnt)
    n=34;C=Exact(E,n)
    print('noncomplete cells',n,check(C,E,[0,C.size-1]+[rng.randrange(C.size) for _ in range(120)]))
    for b,k,mark in [(2,6,False),(3,5,True),(3,7,True),(4,4,True)]:
        C=Orbit(star,b,k,mark);v=check(C,star,range(C.size))
        print('orbit b k marked',b,k,mark,'pairs',v)
        seed=C.encode(0)
        pairs={C.encode(i) for i in range(C.size)}
        # Generators of S_k and the cyclic action preserve this full orbit.
        def images(x):
            yield x[b:2*b]+x[:b]+x[2*b:]
            yield x[b:]+x[:b]
            if mark:yield sum((shift(x[i:i+b],1) for i in range(0,len(x),b)),())
        reachable={seed};queue=[seed]
        while queue:
            for v in zip(*map(images,queue.pop())):
                if v not in reachable:reachable.add(v);queue.append(v)
        assert pairs==reachable
    # In the 2:1,1:3 example the phase walks irrationally on a circle.
    h=log(6);t=log(3*log(3)/log(2))/h
    sigma=sqrt(log(2)*log(3));lam=2**t+3**(1-t)
    for n in (40,271,1013,3203):
        z=sum(comb(n,j)*min(2**j,3**(n-j)) for j in range(n+1))
        delta=(n*log(2))%h
        main=h/(sigma*sqrt(2*pi))*(exp(-t*delta)/(1-exp(-t*h))+exp((1-t)*(delta-h))/(1-exp(-(1-t)*h)))
        scaled=exp(log(z)+.5*log(n)-n*log(lam))
        print('lattice n',n,'scaled %.9f leading %.9f'%(scaled,main))
    print('ALL CHECKS PASSED')
if __name__=='__main__':tests()
