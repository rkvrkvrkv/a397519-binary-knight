"""Generate actual A397519 terms and collect within-row parity-switch counts."""
from argparse import ArgumentParser

def zeros(x):
    return ((1<<max(1,x.bit_length()))-1)^x

def greedy():
    yield 0
    used={0}
    mex=1
    V,U=0,1
    cursors={}
    while True:
        forbid=(V<<1)|(V>>1)|(U<<2)|(U>>2)
        r=mex.bit_length()
        while True:
            lead=1<<(r-1)
            req=forbid&(lead-1)
            free=(lead-1)^req
            key=(lead,req)
            # Round the lower bound up to the first value with the required ones.
            v=max(cursors.get(key,lead|req),mex)
            if v<2*lead and (req&~v):
                lo=(1<<(req&~v).bit_length())-1
                v=(v&~lo)|(req&lo)
            while v<2*lead and v in used:
                low=v&free
                if low==free:
                    v=2*lead
                    break
                v=lead|req|((low-free)&free)
            cursors[key]=v
            if v<2*lead:break
            r+=1
        used.add(v)
        while mex in used:mex+=1
        V,U=U,zeros(v)
        yield v

def changes(z):
    old=None
    n=0
    while z:
        a=z&-z
        p=a.bit_length()&1
        n+=int(old is not None and old!=p)
        z-=a
        old=p
    return n

def measure(n):
    from collections import Counter
    L=n.bit_length()-1
    mask=(1<<(2*L))-1
    seq=greedy()
    h=Counter()
    pairs=Counter()
    last=None
    v,u=0,0
    seen=set()
    f01=0
    for i in range(n):
        x=next(seq)
        z=zeros(x)
        forbid=v*2 | (v>>1) | u*4 | (u>>2)
        assert not z&forbid
        if not (forbid&3):f01+=1
        if i<2000:
            t=0
            while t in seen or zeros(t)&forbid:t+=1
            assert t==x
            seen.add(t)
        v,u=u,z
        s=changes(z&mask)
        h[s]+=1
        if last is not None:pairs[max(s,last)]+=1
        last=s
    assert sum(h.values())==n and sum(pairs.values())==n-1
    print('N',n,'L',L,'rows with at least one change',n-h[0],'free 01',f01,flush=True)
    for k in (1,2,3,4,5):
        e=sum(pairs[j] for j in range(k))
        print('threshold',k,'qualifying rows',n-sum(h[j] for j in range(k)),
              'qualifying consecutive pairs',n-1-e,'exceptions',e,flush=True)
    print('histogram',sorted(h.items()),flush=True)

if __name__=='__main__':
    parser=ArgumentParser(description=__doc__)
    parser.add_argument('n',type=int,nargs='?',default=100000)
    n=parser.parse_args().n
    if n<2 or not __debug__:parser.error('Use n>=2 with assertions enabled')
    measure(n)
