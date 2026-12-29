"""Integer checker for Alice binary opposite (2,4,4).
Files required: catalog.py, frontier.py, profile244.py, fourfour.json.gz.
"""
from profile244 import *
from pathlib import Path
import gzip,json,sys
from time import process_time

def checks(cert):
    used=set();tested=Counter()
    def use(r,d=None):
        tag=key(r,d)
        if tag in used:return True
        if tag not in cert:return False
        verify(r,d,cert[tag])
        used.add(tag)
        tested['terms']+=len(cert[tag])
        return True
    def graph(r,v):
        for D in options244(r,v):
            if all(key(r,d) in cert for d in D):
                for d in D:use(r,d)
                return True
        return False
    for x,r in enumerate(kinds244()):
        if x%20==0:
            for cache in (axis244,canon244,materialize,canonical,relabels):
                cache.cache_clear()
        if x%500==0 and '--progress' in sys.argv:
            print('replay',x,len(used),round(process_time(),1),flush=True)
        tested['lists']+=1
        if use(r):
            tested['direct']+=1
            continue
        for b,v,miss,c in profile(r):
            tested['intermediate']+=1
            if forbidden(r,v,miss):
                tested['raw-blocked']+=1
                continue
            if not any(True for _ in refined(r,v,miss,c)):
                tested['no-types']+=1
                continue
            unresolved=[]
            for q,w in refined(r,v,miss,c):
                if forbidden(q,w,miss):
                    tested['refined-blocked']+=1
                    continue
                if use(q):tested['refined-direct']+=1
                else:unresolved.append((q,w))
            if not unresolved:continue
            if unresolved[0][0]!=r and graph(r,v):
                tested['raw-incidence']+=1
                continue
            for q,w in unresolved:
                if not graph(q,w):
                    raise RuntimeError(('unproved',x,q,w,miss))
                tested['refined-incidence']+=1
    print('certificates',len(used),flush=True)
    print('exclusions',dict(tested),flush=True)
    return used

def main():
    args=sys.argv[1:]
    slim='--slim' in args
    root=Path(__file__).parent
    path=root/('work244.gz' if slim else 'fourfour.json.gz')
    with gzip.open(path,'rt') as f:cert=json.load(f)
    used=checks(cert)
    if slim:
        with gzip.open(root/'fourfour.json.gz','wt',compresslevel=5) as f:
            json.dump({k:cert[k] for k in used},f,separators=(',',':'),sort_keys=True)
    elif used!=set(cert):
        raise RuntimeError('extra certificates')
    print('PASS',round(process_time(),2))
if __name__=='__main__':main()
