#!/usr/bin/env bash
# Run from any directory with bash. Temporary build files stay outside this tree.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
base=$(cd "$(dirname "$0")" && pwd)
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT
mode=${1:-all}
case "$mode" in
  all|python|lean|rebuild) ;;
  *) echo "Use python, lean, rebuild, or all"; exit 2 ;;
esac
if [[ $mode == python || $mode == all ]]; then
  (cd "$base/petrov" && python3 -B local_check.py local.cert && python3 -B connector.py && python3 -B band_test.py 16)
  (cd "$base/products" && python3 -B radices.py)
  (cd "$base/orbits" && python3 -B packages.py && python3 -B packages.py 6 96)
fi
if [[ $mode == rebuild || $mode == all ]]; then
  cd "$base/petrov"
  "${CXX:-g++}" -std=c++17 -O2 local.cpp -o "$tmp/games"
  "$tmp/games" > "$tmp/local.cert"
  cmp local.cert "$tmp/local.cert"
  mkdir "$tmp/formal"
  cp local_check.py "$tmp/"
  cp formal/ribbon_gen.py "$tmp/formal/"
  python3 -B "$tmp/formal/ribbon_gen.py"
  for f in formal/Game*.lean; do cmp "$f" "$tmp/$f"; done
  echo 'Certificate and all 18 Lean game proofs reproduced byte for byte'
fi
if [[ $mode == lean || $mode == all ]]; then
  export LEAN_PATH="$tmp"
  lean --version
  cd "$base/petrov/formal"
  lean -j1 -o "$tmp/Ribbon.olean" Ribbon.lean
  for f in Game*.lean CubicDescent.lean; do lean -j1 "$f"; done
  cd "$base/orbits/formal"
  lean -j1 RareLevels.lean
  cd "$base/products/formal"
  lean -j1 -o "$tmp/Overlap.olean" Overlap.lean
  lean -j1 Weights.lean
  lean -j1 Radices.lean
fi
echo "PASS $mode"

