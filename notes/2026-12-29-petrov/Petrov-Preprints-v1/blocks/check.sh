#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
if [[ -f SHA256SUMS ]]; then
    python3 - <<'PY'
from pathlib import Path
from hashlib import sha256
for line in Path('SHA256SUMS').read_text().splitlines():
    digest,name=line.split('  ',1)
    if sha256(Path(name).read_bytes()).hexdigest()!=digest:
        raise SystemExit('Checksum mismatch for '+name)
print('SHA256 PASS')
PY
fi
compiler="${CXX:-g++}"
"$compiler" -std=c++17 -O3 Thirteen/decode.cpp -o "$work/decode"
certificate=Thirteen/Petrov-13-4.txt
"$work/decode" 13 4 "$certificate" | tee "$work/replay.log"
cmp "$work/replay.log" Thirteen/replay.log
if [[ "$*" == *--sat* ]]; then
    python3 Thirteen/audit_sat.py | tee "$work/audit_sat.log"
    cmp "$work/audit_sat.log" Thirteen/audit_sat.log
fi
if [[ "$*" == *--negative* ]]; then
    sed -n '1,2p' "$certificate" > "$work/invalid.txt"
    printf '5 1\n' >> "$work/invalid.txt"
    if "$work/decode" 13 4 "$work/invalid.txt" > "$work/bad.log" 2>&1; then
        echo 'Invalid certificate accepted' >&2
        exit 1
    fi
    grep -E '^FAIL (invalid row set|empty matching event)' "$work/bad.log"
    echo 'PASS damaged certificate rejected'
fi
"$compiler" -std=c++17 -O3 Strong/atoms4.cpp -o "$work/atoms4"
"$work/atoms4" > "$work/atoms4.log"
"$work/atoms4" --reverse >> "$work/atoms4.log"
cmp Strong/atoms4.log "$work/atoms4.log"
echo 'PASS two orders of atom enumeration'
"$compiler" -std=c++17 -O3 Strong/strong4.cpp -o "$work/strong4"
"$work/strong4" > "$work/strong4.log"
cmp Strong/strong4.log "$work/strong4.log"
tail -1 "$work/strong4.log"
for script in General/bounds General/check_lift General/band_general Strong/rainbow_test; do
    python3 "$script.py" > "$work/result"
    cmp "$script.log" "$work/result"
    echo "PASS $script"
done
python3 Examples/padded.py --check Examples > "$work/result"
cmp Examples/padded.log "$work/result"
python3 Examples/padded.py "$work" > "$work/generated"
cmp Examples/padded.log "$work/generated"
for n in 36 47 63; do cmp "Examples/swaps$n.csv" "$work/swaps$n.csv";done
echo 'PASS physical swaps and balanced subsets for n=36,47,63'
echo 'PASS all requested checks'

