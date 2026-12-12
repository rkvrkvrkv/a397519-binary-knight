"""Run all finite checks with Python >= 3.10, without a network connection."""
from pathlib import Path
import subprocess
import sys

if not __debug__ or sys.version_info < (3,10):
    raise SystemExit("Use Python >= 3.10 with assertions enabled.")
home = Path(__file__).resolve().parent
for part in ("gaps","mixed","tree","prefix"):
    if part=="prefix" and "--proof-only" in sys.argv:
        continue
    print("\n---", part, "---", flush=True)
    subprocess.run([sys.executable, "-I", str(home/"checks"/(part+".py"))],check=True)
print("\nAll requested computations passed. The analytic proofs require separate review.")

