"""Run both enumerators first (see README)."""
from pathlib import Path
a=Path('ten.log').read_text().splitlines()
b=Path('independent.log').read_text().splitlines()
assert __debug__ and len(a)==len(b)==156
for T,(u,v) in enumerate(zip(a[:-1],b[:-1]),77):
 t,n,*_,failed=map(int,u.split())
 w,m,all_placements,survived=map(int,v.split())
 assert T==t==w and m==n and failed==survived==0
 assert all_placements==(11 if T==77 else n)
assert a[-1]=='TOTAL 17737 32393 958 4712 0'
print('PASS: identical counts at all 155 lengths after normalizing the free rotation at 77.')
