"""CHSH version 5. Offline certificate replay in a fresh, unpacked directory.
The analytical statements in paper.tex and predecessor sources require human review.
"""
from pathlib import Path
import os,sys,subprocess,argparse,hashlib,json
if not __debug__ or os.getenv("PYTHONOPTIMIZE","") not in ("","0"):
    raise RuntimeError("Enable assertions")
root=Path(__file__).resolve().parent
os.environ['OPENBLAS_NUM_THREADS']='1'
os.environ['OMP_NUM_THREADS']='1'
def run(script,*args):
    p=root/script
    print("\nRunning",script,*args,flush=True)
    subprocess.run([sys.executable,'-B',p.name,*args],cwd=p.parent,check=True)
def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--quick",action="store_true",help="omit both operator positivity proofs")
    parser.add_argument("--stdlib",action="store_true",help="omit the second operator test and coefficient comparison")
    parser.add_argument("--diagnostics",action="store_true",help="also run numerical stress tests with NumPy and SciPy")
    parser.add_argument("--hashes",action="store_true",help="check all files in the manifest first")
    opt=parser.parse_args()
    if opt.hashes:
        lines=(root.parent/"SHA256SUMS").read_text().splitlines()
        for row in lines:
            digest,rel=row.split("  ",1)
            assert hashlib.sha256((root.parent/rel).read_bytes()).hexdigest()==digest,rel
        print("Verified",len(lines),"files")
    data=json.loads((root/'upper'/'best.json').read_text())
    assert (data['k'],data['delta'],data['scale'],data['rot'])==('.661583226',6,1999470,2)
    assert data['W']==[31483574,50375293,220360068,388264086,309516979]
    for name in ['check_constants.py','support/constants.py','bracket/components.py',
                 'bracket/verify.py','bracket/crosscheck.py','upper/twirl_check.py']:
        run(name)
    if not opt.quick:
        run('upper/dettilt.py','best.json')
        if not opt.stdlib:
            run('upper/validate_best.py')
            run('upper/positive.py','best.json')
    if opt.diagnostics:
        for name in ['mass/stress.py','bracket/stress.py','bracket/attack.py']:
            run(name)
    if opt.quick: print("CAUTION. Both upper positivity tests omitted.")
    elif opt.stdlib: print("The matrix-coefficient method was omitted.")
    print("Selected finite checks finished. Analytic reductions require separate review.")
if __name__=="__main__":main()

