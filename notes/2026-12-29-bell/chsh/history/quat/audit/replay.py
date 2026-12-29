"""Run from the root of an unpacked archive. Python 3 and NumPy."""
import argparse,sys,hashlib,subprocess
from pathlib import Path
if not __debug__:raise RuntimeError('Assertions required')
root=Path(__file__).resolve().parent
def run(path,*args):
 p=root/path
 print('\nRunning',path,*args,flush=True)
 subprocess.run([sys.executable,'-B',p.name,*args],cwd=p.parent,check=True)
if __name__=='__main__':
 parser=argparse.ArgumentParser()
 parser.add_argument('--workers',type=int,default=1,help='more than 1 needs Unix fork')
 parser.add_argument('--quick',action='store_true',help='skip both large matrix certificates')
 args=parser.parse_args()
 if (root/'SHA256SUMS').exists():
  for row in (root/'SHA256SUMS').read_text().splitlines():
   h,p=row.split('  ',1)
   assert hashlib.sha256((root/p).read_bytes()).hexdigest()==h,p
  print('Manifest OK',flush=True)
 run('symmetry.py');run('cap_exact.py');run('audit.py')
 for f in ['components','verify','crosscheck']:run('lower/'+f+'.py')
 if args.quick:print('Quick run omits both matrix certificates')
 else:
  for path in ['proof.json','cap.json']:run('check.py',path,str(args.workers))
  print('PASS: all finite checks. The analytic proofs still require mathematical review.')
