"""Verify the self-contained evidence without importing the exploratory searches."""
import sys, subprocess, hashlib, os
from pathlib import Path
from tempfile import TemporaryDirectory
import shutil
root=Path(__file__).resolve().parent
if not __debug__ or os.environ.get('PYTHONOPTIMIZE'): raise SystemExit('Turn optimization off')
if '--hashes' in sys.argv:
 for line in (root.parent/'SHA256SUMS').read_text().splitlines():
  h,p=line.split('  ',1)
  assert hashlib.sha256((root.parent/p).read_bytes()).hexdigest()==h,p
 print('Manifest OK',flush=True)
def run(wd,*args):
 print('>>>',wd.name,*args,flush=True)
 subprocess.run(args,cwd=wd,check=True,env={**os.environ,'PYTHONDONTWRITEBYTECODE':'1','OPENBLAS_NUM_THREADS':'1','OMP_NUM_THREADS':'1'})
with TemporaryDirectory() as d:
 base=Path(d)/'v9'
 for part in ('lower','upper','third','core'):
  shutil.copytree(root/part,base/part,ignore=shutil.ignore_patterns('*.so','__pycache__','bern_packed'))
 py=sys.executable
 if '--inherited' in sys.argv:
  run(base/'third','sh','audit/replay.sh')
 if '--only-inherited' not in sys.argv:
  for f in ('check','blocks','obstruction'): run(base/'lower',py,f+'.py')
  for f in ('rounding','refute'): run(base/'upper',py,f+'.py')
  for f in ('crosscheck','verify'): run(base/'third',py,f+'.py')
  if '--portable' in sys.argv:
   run(base/'upper',py,'check.py')
  else:
   run(base/'upper','g++','-O3','-std=c++17','-shared','-fPIC','fast_exact.cpp','-o','exact.so','-lgmpxx','-lgmp')
   run(base/'upper',py,'accelerated.py')
 if '--audit-only' not in sys.argv:
  run(base/'core',py,'constants.py')
  run(base/'core',py,'lift.py')
 print('All selected checks passed',flush=True)
