#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/Proof"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
python3 ten.py > "$work/ten.log"
cmp "$work/ten.log" ten.log
g++ -std=c++17 -O2 independent.cpp -o "$work/enumerate"
"$work/enumerate" > "$work/independent.log"
cmp "$work/independent.log" independent.log
python3 compare.py
python3 hallcert.py
python3 strict.py
python3 strictcheck.py
python3 constructive.py
python3 positive.py
python3 swaps77.py "$work/test.csv"
cmp "$work/test.csv" Swaps77.csv
echo 'PASS ten'

