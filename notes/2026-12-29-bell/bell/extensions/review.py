#!/usr/bin/env python3
"""Replay selected Bell computations on a fresh extracted copy. Python 3.10+."""
from pathlib import Path
import argparse, os, sys, tempfile, shutil, subprocess, hashlib, time
root=Path(__file__).resolve().parent
ap=argparse.ArgumentParser(description=__doc__)
ap.add_argument("--full",action="store_true",help="also run long CPU checks and C++ searches")
ap.add_argument("--numeric",action="store_true",help="also run optional NumPy diagnostics")
ap.add_argument("--manifest-only",action="store_true")
args=ap.parse_args()
if not __debug__ or sys.version_info<(3,10):
    raise RuntimeError("Enable assertions. Use Python >=3.10")
os.environ.update(OPENBLAS_NUM_THREADS="1",MKL_NUM_THREADS="1",OMP_NUM_THREADS="1",PYTHONDONTWRITEBYTECODE="1")
os.environ.pop("PYTHONOPTIMIZE",None)
mf=root/"SHA256SUMS"
if mf.exists():
    for line in mf.read_text().splitlines():
        h,f=line.split("  ",1)
        if hashlib.sha256((root/f).read_bytes()).hexdigest()!=h:
            raise RuntimeError(f+" hash differs")
    print("Archive files verified",flush=True)
elif args.manifest_only:raise FileNotFoundError(mf)
if args.manifest_only:raise SystemExit
start=time.time()
def run(path,command,env=None):
    if isinstance(command,str):command=[sys.executable,"-B",*command.split()]
    print("\nRunning",path,*(str(x) for x in command[1:]),flush=True)
    subprocess.run(command,cwd=root/path,check=True,env=env)
run("TwoBits","construct.py verify bits8.json multi3.json multi7.json")
run("Three/examples233","construct.py verify binary13.json profile233.json profile333.json")
run("Five","witness.py verify six.json")
run("Five","witness.py verify seven.json")
run("Qutrit","qutrit.py")
run("Qutrit","chains.py")
for name in ("ideal","null","uniform"):run("Qutrit","qutrit.py --counts synthetic-"+name+".csv")
run("First","first.py --through 16 --ternary 10")
run("First","ternary_synchronous_check.py")
run("First","lcm_chain_check.py")
run("First","pure_state_check.py")
run("First","lcm_compare.py")
if args.numeric:
    run("First","ternary_covariance_check.py 6")
    run("First","ternary_heat_check.py 12")
if args.full:
    run("Five","check.py")
    with tempfile.TemporaryDirectory() as tmp:
        exe=str(Path(tmp)/"run")
        for build in ("three_233","three_233_bases"):
            run("Three",["g++","-std=c++17","-O3",build+".cpp","-o",exe])
            got=subprocess.check_output([exe],cwd=root/"Three",text=True)
            print(got,flush=True)
            assert got.strip()==(root/"Three"/(build+".log")).read_text().strip()
        run("Five",["g++","-std=c++17","-O3","price.cpp","-o",exe])
        run("Five","second.py",env={**os.environ,"PRICE":exe})
print("Selected checks passed. Elapsed seconds",round(time.time()-start,1))
