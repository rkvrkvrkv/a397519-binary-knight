"""Second implementation. Blocks of candidates are skipped only when every
integer in the skipped interval has a particular forbidden displayed digit."""
from functools import lru_cache
from pathlib import Path
import runpy

def independent(label,n=10001):
    base=3 if label=='A396426' else 2
    zero=label=='A397519'
    @lru_cache(maxsize=60000)
    def positions(v):
        # Descending order, storing the place value instead of the exponent.
        places=[]
        w=1
        while True:
            v,r=divmod(v,base)
            if (r==0)==zero:places.append((w,r))
            if not v:break
            w*=base
        return tuple(places[::-1])
    seq=[];seen=set();mex=0
    rules=[(1,0)] if label=='A109812' else [(1,2),(2,1)]
    for t in range(n):
        forbidden=set()
        for lag,step in rules:
            if t<lag:continue
            f=base**step
            for w,d in positions(seq[-lag]):
                bad=d if base==2 else 3-d
                forbidden.add((w*f,bad))
                if w>=f:forbidden.add((w//f,bad))
        while mex in seen:mex+=1
        x=mex
        while True:
            for w,d in positions(x):
                if (w,d) in forbidden:
                    x=(x//w+1)*w
                    break
            else:
                if x not in seen:break
                x+=1
        seen.add(x);seq.append(x)
    return seq

if __name__=="__main__":
    prefix=runpy.run_path(str(Path(__file__).with_name('sequence_test.py')))['prefix']
    for label in ('A394166','A396426','A397519','A109812'):
        s=independent(label)
        assert s==prefix(label,10001)
        print(label,"direct digit jumps and lower-block sieve agree on all",len(s),"rows.",flush=True)

