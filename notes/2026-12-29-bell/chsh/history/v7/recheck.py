"""Check all new v7 algebra and, if requested, payload hashes."""
from pathlib import Path
import subprocess,sys,hashlib
if not __debug__:raise RuntimeError('Assertions required')
d=Path(__file__).resolve().parent
if '--hashes' in sys.argv:
    lines=(d.parent/'SHA256SUMS').read_text(encoding="utf-8").splitlines()
    for line in lines:
        h,f=line.split("  ",1)
        assert hashlib.sha256((d.parent/f).read_bytes()).hexdigest()==h,f
    print('PASS: archive hashes',len(lines),flush=True)
for path in ('patch.py','identities.py','price/check.py','rigid/check.py',
             'rigid/independent.py','terminal/check_identities.py'):
    print('\nRunning',path,flush=True)
    subprocess.run([sys.executable,'-B',path],cwd=d,check=True)
print('PASS: v7 finite algebra. The analytic proofs require manual review.')

