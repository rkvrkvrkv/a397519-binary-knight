"""Offline checks for draft 6. The analytic proofs are written in the paper."""
import os,sys,json,hashlib,subprocess,argparse
from pathlib import Path
if not __debug__ or os.environ.get('PYTHONOPTIMIZE','') not in ('','0'):
    raise RuntimeError("Enable assertions")
root=Path(__file__).resolve().parent
def run(path,*args):
    p=root/path
    print("Checking",path,*args,flush=True)
    subprocess.run([sys.executable,'-B',p.name,*args],cwd=p.parent,check=True)
if __name__=="__main__":
    os.environ.update(OPENBLAS_NUM_THREADS='1',OMP_NUM_THREADS='1')
    ap=argparse.ArgumentParser()
    ap.add_argument('--quick',action='store_true',help='skip the long sector trees')
    ap.add_argument('--legacy',action='store_true',help='also verify superseded upper proof and all 5.1 auxiliary checks')
    ap.add_argument('--workers',default='1',help='more than 1 needs Unix fork in original audit')
    ap.add_argument('--hashes',action='store_true')
    ns=ap.parse_args()
    if ns.hashes:
        for line in (root.parent/'SHA256SUMS').read_text().splitlines():
            h,f=line.split('  ',1)
            assert hashlib.sha256((root.parent/f).read_bytes()).hexdigest()==h,f
        print("Full manifest OK")
    run('replay.py',*([] if ns.legacy and not ns.quick else ['--quick']))
    if ns.legacy:run('new_checks.py')
    for test in ['priority_ratio.py','qmass/rigid_check.py','qsupport/angular.py','qprobe/verify.py','qprobe/crosscheck.py','grow/analytic.py','grow/dispersion.py','grow/negative.py']:
        run(test)
    lower=json.loads((root.parent/'quat/audit/proof.json').read_text())
    upper=json.loads((root/'grow/upper60/proof.json').read_text())
    assert lower.pop('k')=='0.66158062' and upper.pop('k')=='0.66158060' and lower==upper
    assert (root/'bracket/witness.json').read_bytes()==(root.parent/'quat/audit/lower/witness.json').read_bytes()
    run('../quat/audit/replay.py','--workers',ns.workers,*(['--quick'] if ns.quick else []))
    run('../quat/audit/physical.py')
    if not ns.quick:
        run('quaternion/second.py')
        run('quaternion/independent.py',ns.workers)
        run('../quat/audit/check.py',str(root/'grow/upper60/proof.json'),ns.workers)
        run('quaternion/tight_upper.py',ns.workers)
        run('grow/mixture.py','strict300/cap.json','4/5',ns.workers)
        run('quaternion/mixproof.py',ns.workers)
    else:print('Quick run omits the large quaternion sector tests.')
    print('PASS selected draft 6 checks. Analytic reductions require review.')
