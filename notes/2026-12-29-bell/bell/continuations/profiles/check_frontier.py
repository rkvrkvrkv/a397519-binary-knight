"""Integer certificate checker for a stronger binary-side criterion.
Requirements: Python >= 3.10, catalog.py and frontier.py. No LP solver.
"""
from frontier import *
from pathlib import Path
from collections import Counter
import sys,gzip,json

def checks(cert,upper,count_all=False):
    used=set();terms=0
    def use(r,d=None):
        nonlocal terms
        tag=key(r,d)
        if tag not in used:
            c=cert[tag]
            verify(r,d,c)
            used.add(tag)
            terms+=len(c)
    for N in range(21,upper+1):
        counts=Counter();master=Counter()
        for r in kinds(N):
            basic=key(r)
            if not count_all and basic in cert:
                use(r)
                continue
            cases=spec(r,N);missing=basic not in cert
            count=0
            for b,v in cases:
                count+=1
                if not missing:continue
                for D in options(r,b,v):
                    if all(key(r,d) in cert for d in D):
                        for d in D:use(r,d)
                        master['none' if not D else 'proved']+=1
                        break
                else:raise RuntimeError(('unproved',N,r,b,v))
            if count:
                counts['patterns']+=1
                counts['counts']+=count
                if missing:
                    counts['hard']+=1
                    counts['need']+=count
                else:
                    use(r)
        print('N',N,'enumeration',dict(counts),'support',dict(master),flush=True)
    print('certificates',len(used),'weighted terms',terms,flush=True)
    return used

def main():
    args=sys.argv[1:]
    slim='--slim' in args
    upper=int(args[0]) if args else 22
    root=Path(__file__).parent
    path=root/(f'angle{upper}b.gz' if slim else f'frontier{upper}.json.gz')
    with gzip.open(path,'rt') as f:cert=json.load(f)
    used=checks(cert,upper,slim or '--all' in args)
    if slim:
        with gzip.open(root/f'frontier{upper}.json.gz','wt') as f:
            json.dump({k:cert[k] for k in used},f,separators=(',',':'),sort_keys=True)
    elif used!=set(cert):
        raise RuntimeError('extra certificates')
    print('PASS')
if __name__=='__main__':main()

