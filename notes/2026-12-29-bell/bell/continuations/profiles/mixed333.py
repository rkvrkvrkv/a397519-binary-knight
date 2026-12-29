"""Supplementary integer certificates for a mixed-alphabet reduction.
Uses the same test catalog as Bell-Widths. Verification needs only Python.
"""
from catalog import *
import json,sys
def cases():
    rows=[a for a in types() if a[0] in (3,4,7) and a[2]==-1]
    for k in (5,6):
        for r in combinations_with_replacement(rows,k):
            if not any(t==7 for t,h,u in r):continue
            if sum(min(t,5) for t,h,u in r)!=20:continue
            if r==min(relabel(r,p) for p in permutations(AXES)):yield r

if __name__=='__main__':
    if '--find' in sys.argv:
        from find_widths import find
        cert={key(r):find(r) for r in cases()}
        if not all(cert.values()):raise RuntimeError('open case')
        with open('mixed333.json','w') as f:json.dump(cert,f,separators=(',',':'),sort_keys=True)
    with open('mixed333.json') as f:cert=json.load(f)
    count=Counter()
    for r in cases():
        verify(r,None,cert[key(r)])
        count[(len(r),sum(t==7 for t,h,u in r))]+=1
    if sum(count.values())!=len(cert):raise RuntimeError('extra certificate')
    print('by rows, unrestricted rows',dict(count))
    print('certificates',len(cert),'weighted tests',sum(len(d) for d in cert.values()))
    print('PASS')

