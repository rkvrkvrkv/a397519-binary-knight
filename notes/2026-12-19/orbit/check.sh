#!/bin/sh
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
cp Overlap.lean Examples.lean Audit.lean lean-toolchain "$work/"
cd "$work"
export LEAN_PATH=.
lean --version
lean -j1 -o Overlap.olean Overlap.lean
lean -j1 -o Examples.olean Examples.lean
lean -j1 Audit.lean >audit.txt
cat audit.txt
python3 - <<'PY'
from pathlib import Path
import re
source = Path('Audit.lean').read_text()
result = Path('audit.txt').read_text()
checks = re.findall(r"^#print axioms (\S+)", source, re.M)
assert len(checks) == 14
for target in checks:
    hit = re.search("'" + re.escape(target) + r"' (?:depends on axioms:\s*\[([^\]]*)\]|does not depend on any axioms)", result)
    assert hit, target
    deps = {d.strip() for d in (hit.group(1) or '').split(',') if d.strip()}
    assert deps <= {'propext', 'Classical.choice', 'Quot.sound'}, (target, deps)
print('14 dependency checks passed.')
PY
cat >Reject.lean <<'LEAN'
import Examples
example : Overlap.ml Overlap.Examples.bsc Overlap.Examples.out Overlap.Examples.U = 2521 := by decide
LEAN
if lean Reject.lean >reject.txt 2>&1; then
  echo 'Unexpectedly accepted a false ML score.' >&2
  exit 1
fi
grep -q 'decide' reject.txt
echo 'The deliberately false ML score 2521 was rejected.'
