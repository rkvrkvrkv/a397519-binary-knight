"""Standalone verification with catalog.py and widths.json.gz.
Run python3 -B check_widths.py in this directory, no solver required.
"""
from catalog import *
import json,gzip

with gzip.open('widths.json.gz','rt') as f:
    cert=json.load(f)
checked=set()
def use(r,d=None):
    k=key(r,d)
    if k in checked:return True
    if k not in cert:return False
    verify(r,d,cert[k])
    checked.add(k)
    return True

n=m=0
for r in general():
    n+=1
    if use(r):continue
    if any(t!=4 or u!=-1 for t,h,u in r):raise RuntimeError('general residual')
    m+=1
print('general effective cost 20',n,'all-missing residuals',m)
n=0
for r,d in star():
    n+=1
    if not use(r,d):raise RuntimeError('width four')
print('width-four path cases',n)

n=Counter();m=Counter();directions=Counter()
for r,lists in prism():
    k=len(r)
    n[k]+=len(lists)
    if use(r):continue
    m[k]+=len(lists)
    for counts in lists:
        for d in graphs(r,counts):
            directions[k]+=1
            if not use(r,d):raise RuntimeError('width five')
for k in sorted(n):
    print('rows',k,'profiles',n[k],'residuals',m[k],'directional cases',directions[k])
n=0
for r in ternary():
    n+=1
    if not use(r):raise RuntimeError('ternary residual')
print('three ternary settings',n)
if len(checked)!=len(cert):raise RuntimeError('unused entries')
print('verified integer certificates',len(checked),'weighted tests',sum(len(c) for c in cert.values()))
print('PASS')
