"""Reproduce the finite checks for Power bounds and mixed zeros. Python 3.10+."""
from pathlib import Path
from subprocess import run
from sys import executable, version_info

if not __debug__ or version_info < (3,10):
    raise SystemExit("Use Python 3.10 or later, without optimization.")
folder=Path(__file__).resolve().parent/"checks"
for name in ["gaps","tree","edits","mixed","components","reduction","local","reset","fibonacci","moving","prefix"]:
    print("\n==",name+" ==" ,flush=True)
    job=run([executable,"-I",str(folder/(name+".py"))],check=True,stdout=-1,text=True)
    print(job.stdout,end="")
    if name in ("mixed","components"):
        sig,=[s for s in job.stdout.splitlines() if s.startswith("Cycle states SHA-256:")]
        if name=="mixed":expected=sig
        else:assert sig==expected
print("\nAll finite checks passed. The analytic proofs require independent review.")
