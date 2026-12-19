#!/usr/bin/env bash
# Clean build. Compiler diagnostics and dependency lists are part of the output.
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cp SingleZero.lean Shield.lean Neighbours.lean Packing.lean "$tmp/"
cd "$tmp"
export LEAN_PATH=.
lean --version
echo 'f61fb440cacdcaa0b256bffe1916f3b917e9b14a7732d9dde4f93a3fd12d12e1  SingleZero.lean' | sha256sum --check
if grep -nE '\b(sorry|admit|axiom|native_decide|unsafe)\b' ./*.lean; then
  echo "Unexpected source token"
  exit 1
fi
for module in SingleZero Shield Neighbours Packing; do
  echo "Building $module.lean"
  lean -o "$module.olean" "$module.lean" | tee "$module.log"
  expected=$(grep -c '^#print axioms ' "$module.lean")
  actual=$(grep -cE "^'Knight\\.[^']+' (does not depend on any axioms|depends on axioms: \\[(propext|Classical\\.choice|Quot\\.sound)(, (propext|Classical\\.choice|Quot\\.sound))*\\])$" "$module.log" || true)
  test "$actual" -eq "$expected"
done
printf 'import Packing\nexample : (0 : Nat) = 1 := by rfl\n' > Negative.lean
if lean Negative.lean > negative.log 2>&1 || ! grep -q '^Negative.lean:2:.*error:' negative.log; then
  cat negative.log
  exit 1
fi
echo 'Negative control passed. Lean rejected the false equality.'
echo 'Clean build and dependency checks passed.'
