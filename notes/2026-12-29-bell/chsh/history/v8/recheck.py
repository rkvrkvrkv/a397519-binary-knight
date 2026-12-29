import sys,hashlib,subprocess
from pathlib import Path
if not __debug__: raise RuntimeError("Enable assertions")
base=Path(__file__).resolve().parent
if '--hashes' in sys.argv:
 for line in (base.parent/'SHA256SUMS').read_text().splitlines():
    digest,path=line.split('  ',1)
    assert hashlib.sha256((base.parent/path).read_bytes()).hexdigest()==digest,path
 print("PASS hashes",flush=True)
files=['field/mass.py','field/massindependent.py','field/verify.py','field/cross.py','connection.py','independent.py','algebra.py','normal/check.py','normal/random_cross.py','saddle/check_identities.py','saddle/benchmark_check.py']
for x in files:
 p=base/x
 r=subprocess.run([sys.executable,'-B',p.name],cwd=p.parent,capture_output=True,text=True)
 if r.returncode:
    print(x,r.stdout[-500:],r.stderr);sys.exit(1)
 print('OK',x, r.stdout.strip().splitlines()[-1],flush=True)
print('PASS',len(files),'checks. Random tests are diagnostic only.')