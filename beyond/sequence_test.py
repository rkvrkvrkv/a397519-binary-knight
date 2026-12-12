"""Independent finite illustrations. The proofs do not use a prefix extrapolation.
Seed values transcribed from https://oeis.org/<identifier> (credits in README)."""
from functools import lru_cache
from hashlib import sha256
from itertools import product
from math import log2
SEEDS={"A394166":[0,1,2,4,8,5,10,16,32,3,33,48,256,6,34,64,40,17,9,65,41,80,128,7,130,144,18,19,146,272,512,20,42,21,136,68,138,69,160,81,11,257,168,84,162,85,170,260,514,36,66,37,258,129,24,25,384,385,26,1024,192,12],"A396426":[0,1,2,3,6,4,5,27,9,7,10,30,11,28,29,31,36,12,13,37,39,40,81,82,8,18,20,24,15,54,45,21,17,55,83,32,19,33,56,35,72,60,25,57,99,162,26,23,164,61,16,243,47,48,245,87,62,89,168,101,59,88,163,84,14,34,90],"A397519":[0,1,2,3,6,4,7,15,5,8,13,31,21,10,23,11,29,14,37,30,61,26,53,27,55,42,63,43,85,46,87,47,12,28,79,95,9,25,127,111,20,62,119,18,183,126,22,38,54,190,86,110,94,174,118,175,214,191,215,58,93,59,117,106],"A109812":[1,2,4,3,8,5,10,16,6,9,18,12,17,14,32,7,24,33,20,11,36,19,40,21,34,13,48,15,64,22,41,66,25,38,65,26,37,72,23,96,27,68,35,28,67,44,80,39,88,128,29,98,129,30,97,130,45,82,132,42,69,50,73,52,74,49,70,56,71,136,51],"A396188":[1,2,3,4,7,8,15,22,12,30,59,96,236,168,400,662,1086,1365,1993,4492,6818,11972,16144,25603,51403,82792,107501,209168,319861,521224,833093,1347411,2199415,3497125,4939391,8103417,13402849,22079362,34031050,58436658,93426882,141277679]}

def near(x,d):
    return x<<d | x>>d
@lru_cache(maxsize=16384)
def tern(x):
    a=b=t=0
    while x:
        x,r=divmod(x,3)
        if r==1:a|=1<<t
        if r==2:b|=1<<t
        t+=1
    return a,b

class Selector:
    def __init__(self,name):
        self.name=name
        self.base=3 if name=='A396426' else 2
        self.zero=name=='A397519'
        self.width=8 if self.base==3 else 13
        Q=self.Q=self.base**self.width
        self.all=(1<<Q)-1
        self.remaining={}
        self.start=0
        self.ban={}
        for lead in [False,True]:
            for i in range(self.width):
                for b in range(self.base-1):
                    self.ban[lead,i,b]=sum(1<<x for x in range(Q) if self.digits(x,lead)[b]>>i&1)
    def digits(self,x,lead=False):
        if self.zero:
            return ((1<<(self.width if lead else max(x.bit_length(),1)))-1-x,)
        if self.base==3:return tern(x)
        return (x,)
    def take(self,blocked):
        # Split candidates into consecutive blocks of Q values.
        # Test all lower parts in parallel and the higher part separately.
        while not self.remaining.get(self.start,self.all):self.start+=1
        usable={}
        p=self.start
        while True:
            if p and any(a & (b>>self.width) for a,b in zip(self.digits(p),blocked)):
                p+=1
                continue
            lead=p!=0
            if lead not in usable:
                mask=self.all
                for d,b in enumerate(blocked):
                    b&=(1<<self.width)-1
                    while b:
                        i=b.bit_length()-1
                        mask&=~self.ban[lead,i,d]
                        b^=1<<i
                usable[lead]=mask
            left=self.remaining.get(p,self.all)
            ok=left&usable[lead]
            if ok:
                bit=ok&-ok
                x=p*self.Q+bit.bit_length()-1
                self.remaining[p]=left^bit
                return x
            p+=1

def prefix(name,size):
    pick=Selector(name);old=last=(0,)*(pick.base-1)
    values=[];seen=set()
    for t in range(size):
        if name=='A109812':blocked=last
        else:
            blocked=tuple(near(a,1)|near(b,2) for a,b in zip(old,last))
            if pick.base==3:blocked=blocked[::-1]
        x=pick.take(blocked)
        z=pick.digits(x)
        assert not any(a&b for a,b in zip(z,blocked)) and x not in seen
        if t<350:
            # Direct digit-by-digit definition, independent of the sieve.
            def positions(u):
                if u==None:return set()
                digs=(bin(u)[2:][::-1] if pick.base==2 else None)
                if digs is None:
                    digs=''
                    while u:
                        u,d=divmod(u,3);digs+=str(d)
                return {(i,c) for i,c in enumerate(digs) if (c=="0")==pick.zero}
            bans=set()
            for step,d in ([(1,0)] if name=='A109812' else [(1,2),(2,1)]):
                if len(values)<step:continue
                for i,c in positions(values[-step]):
                    for j in [i+d,i-d]:
                        bans.add((j,str(3-int(c)) if pick.base==3 else c))
            assert x==next(u for u in range(x+1) if u not in seen and not positions(u)&bans)
        if not pick.zero:
            for d,m in enumerate(z):
                while m:
                    i=m.bit_length()-1
                    assert x-(d+1)*pick.base**i in seen
                    m^=1<<i
        values.append(x);seen.add(x);old,last=last,z
    samples=SEEDS[name]
    if name=='A109812':assert values[0]==0 and values[1:1+len(samples)]==samples
    else:assert values[:len(samples)]==samples
    return values

def main():
    for name in ['A394166','A396426','A397519','A109812']:
        X=prefix(name,10001)
        pos={x:i for i,x in enumerate(X)}
        digest=sha256(''.join(f'{i} {x}\n' for i,x in enumerate(X)).encode()).hexdigest()
        print(name,"initial records checked",len(SEEDS[name]),"mex",next(i for i in range(len(X)+1) if i not in pos),"max",max(X))
        print("SHA-256 of lines 'index value' with LF, indices 0 to 10000:",digest,flush=True)
        if name=="A397519":
            assert X[220]+X[229]==2026 and X[220]==1003
            for k,j,l in [(8,70,75),(9,119,95),(10,201,287),(11,348,313)]:
                assert X[j]==2**k-1-32 and X[l]==2**k-1-69 and X[j]-X[l]==37
            print("Example: A397519(220) + A397519(229) = 1003 + 1023 = 2026")
            print("Four explicit pairs at distance 37 verified.")
        if name=='A397519':assert digest=="13e9308fe528b6e3662d49a902bad28d8c853cfbccd30046396bc096c239be70"
        if name=='A394166':
            n=0
            for i,t in enumerate(SEEDS['A396188']):
                if t<len(X):
                    assert pos[1<<i]==t;n+=1
                else: assert 1<<i not in pos
            print('A396188 inverse powers checked within prefix:',n)
        if name=="A396426":
            for choice in ([1,569,2,353],[291,177,51,51]):
                v=sum(X[i] for i in choice)
                assert v==(2027 if choice[0]==1 else 2026)
                print("A396426 example",choice,[X[i] for i in choice],"sum",v)
        if name not in ("A394166","A396426"):continue
        base=3 if name=='A396426' else 2
        for color in range(1,base):
            for k in range(1,40):
                goal={sum(d*base**i for i,d in zip(inds,dgs)) for p in (0,1)
                      for inds in [list(range(p,k,2))] for dgs in product((0,color),repeat=len(inds))}
                if goal-set(pos):
                    print("digit",color,"complete through width",k-1,
                          "first missing at next width in this prefix",min(goal-set(pos)))
                    break
            if base==2:
                assert pos[1344]==194 and pos[682]==142 and 1344+682==2026
                print("Example: A394166(194) + A394166(142) = 1344 + 682 = 2026")
                for v in range(0,2000):
                    assert (v & 0x5555) in pos and (v&0xAAAA) in pos
    print("Finite prefix tests passed, including naive minimization on 350 rows each.")
if __name__=="__main__":main()
