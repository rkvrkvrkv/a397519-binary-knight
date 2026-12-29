"""Reproduce the finite checks supplied with the Bell manuscripts (Python 3.10+).
--core requires only Python and g++ with C++17. --check-files verifies the
supplied SHA256SUMS without running the tests. Run without -O.
"""
from pathlib import Path
import sys, subprocess, hashlib
root=Path(__file__).resolve().parent
if not __debug__:
    raise RuntimeError("Run with assertions enabled")
if "--check-files" in sys.argv:
    lines=(root/'SHA256SUMS').read_text().splitlines()
    for line in lines:
        digest,name=line.split('  ',1)
        if hashlib.sha256((root/name).read_bytes()).hexdigest()!=digest:
            raise RuntimeError("Changed file "+name)
    print("Verified",len(lines),"files.")
    sys.exit(0)
checks=[
    "dimension/verify_ternary", "dimension/verify_four", "dimension/verify_small",
    "dimension/witness", "threshold/VPB-scalar-audit", "threshold/VPB-verify-qubits",
    "threshold/verify_VPB", "facets/check14", "facets/seven_check", "eight/eight", "trials/check_trials"
]
if "--core" not in sys.argv:
    checks+=["threshold/verify_gap_all", "threshold/VPB-onset-check", "qubits/verify_axis",
             "game/identity_check", "game/verify_game"]
if "--nine" in sys.argv:
    checks+=["nine/nine", "nine/nine-table", "nine/nine-two"]
if "--numerics" in sys.argv:
    checks+=["threshold/verify_sharp"]
for test in checks:
    path=root/'tests'/(test+'.py')
    print("Running",test,flush=True)
    subprocess.run([sys.executable,'-B',str(path)],cwd=path.parent,check=True)
print("All",len(checks),"test programs completed. The mathematical arguments still require review.")

