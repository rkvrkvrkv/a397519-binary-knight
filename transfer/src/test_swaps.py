"""Generate actual instances and check every physical exchange independently."""
import random,subprocess,sys,json
from collections import Counter
rng=random.Random(397519)
binary=sys.argv[1] if len(sys.argv)>1 else './swaps'
best=None
def cases(n,k,m):
    src=[j for j in range(k) for _ in range(n)]
    yield src
    yield list(range(k))*n
    for _ in range(m-2):
        rng.shuffle(src);yield src[:]
def run(n,k,m):
    global best
    A=list(cases(n,k,m))
    text=f'{n} {k}\n'+'\n'.join(' '.join(map(str,row)) for row in A)+'\n'
    r=subprocess.run([binary],input=text,capture_output=True,text=True)
    if r.returncode:raise RuntimeError((n,k,r.stderr))
    out=[list(map(int,l.split())) for l in r.stdout.splitlines()]
    assert len(out)==m
    cnt=Counter()
    for x,(steps,*p) in zip(A,out):
        assert len(p)==len(x) and sorted(p)==list(range(n*k))
        y=x[:];moves=[]
        for i,j in enumerate(p):
            assert p[j]==i
            if i<j:
                assert i//k!=j//k
                y[i],y[j]=y[j],y[i]
                if x[i]!=x[j]:moves.append((i,j))
        for i in range(n):assert sorted(y[i*k:i*k+k])==list(range(k))
        cnt[steps]+=1
        if n==10 and k==15 and (best is None or steps>best[0]):
            best=(steps,dict(n=n,k=k,initial=x,final=y,exchanges=moves,steps=steps))
    print(n,k,m,'max reductions',max(cnt),'nontrivial',m-cnt[0],flush=True)
sizes=[(1,7),(2,5),(3,7),(4,6),(5,13),(6,9),(7,10),(8,12),(9,13)]
sizes+=[(10,k) for k in (3,10,11,12,13,14,15,16,17,18,19,25,53,97,103)]
sizes+=[(11,14),(11,19),(12,15),(12,21)]
for n,k in sizes:run(n,k,100)
with open('example.json','w') as f:json.dump(best[1],f,indent=1)
print('Verified',100*len(sizes),'physical configurations. Example reductions',best[0],'nontrivial swaps',len(best[1]['exchanges']))
