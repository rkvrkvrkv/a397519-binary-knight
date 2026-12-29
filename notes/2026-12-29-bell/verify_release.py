"""Offline byte consistency. This does not certify the proofs."""
from pathlib import Path
import hashlib,json
root=Path(__file__).resolve().parent
def check(p,h):
    if not p.is_file() or hashlib.sha256(p.read_bytes()).hexdigest()!=h:
        raise SystemExit('Missing or changed file '+str(p))
n=0
for row in (root/'SHA256SUMS').read_text().splitlines():
    digest,name=row.split('  ',1)
    check(root/name,digest)
    n+=1
data=json.loads((root/'index.json').read_text())
for item in data['documents']:
    check(root/item['pdf'],item['sha256'])
    for k in ('source','guide'):
        if not (root/item[k]).is_file():raise SystemExit('Missing '+item[k])
if {p.relative_to(root).as_posix() for p in root.rglob('*.pdf')}!={d['pdf'] for d in data['documents']}:
    raise SystemExit("Unexpected PDF inventory")
print("OK",n,"files,",len(data['documents']),"indexed PDFs")
