#!/usr/bin/env bash
# Full replay of P(12,k) and min(n,k) <=12. Requires GNU C++20, GNU/Linux, Python >=3.10, xz.
set -euo pipefail
export PYTHONDONTWRITEBYTECODE=1
unset PYTHONOPTIMIZE
cd "$(dirname "$0")"
base=$PWD
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
build(){
    g++ -O3 -march=native -std=c++20 "$1.cpp" -o "$tmp/$1"
}
if [ "$#" = 0 ]; then set -- all;fi
case "$1" in
  metric)
    cd dense
    for h in 4 5 6 8; do python3 metric_check.py "$h" "$h.cert"; done
    head -n -1 4.cert > "$tmp/bad.cert"
    if python3 metric_check.py 4 "$tmp/bad.cert" 2>/dev/null; then exit 1;fi
    echo "PASS shortened metric proof rejected"
    ;;
  light)
    cd light
    for name in tri5 tri70 paired core; do
      build "$name"
      "$tmp/$name" >"$tmp/$name.cert"
      cmp "$tmp/$name.cert" "$name.cert"
      echo "$name regenerated, comparison passed"
      case "$name" in
        tri5) python3 tri5_check.py tri5.cert;;
        tri70) python3 tri70_check.py --all;;
        *) grep PASS "$tmp/$name.cert";;
      esac
    done
    build core_alt
    for l in 8 9 10; do
      for ((m=4;m<=l-3;m++)); do "$tmp/core_alt" "$l" "$m"; done
    done > "$tmp/core_fast.log"
    cmp "$tmp/core_fast.log" core_fast.log
    cat "$tmp/core_fast.log"
    ;;
  audit)
    python3 dense/dense_alt.py dense
    python3 dense/arithmetic.py . light/paired_alt.log
    cd light
    for prog in tri70_alt paired_alt paired_oracle; do build "$prog";done
    "$tmp/tri70_alt" > "$tmp/tri70_alt.cert"
    cmp "$tmp/tri70_alt.cert" tri70_alt.cert
    python3 tri70_match.py tri70_alt.cert tri70.cert
    "$tmp/paired_alt" > "$tmp/paired_alt.log"
    cmp "$tmp/paired_alt.log" paired_alt.log
    "$tmp/paired_oracle" "$tmp/paired_alt.log"
    ;;
  roots)
    cd ../previous
    python3 seven.py seven.cert
    cd "$base/roots"
    build decode5
    xz -dc tri.xz > "$tmp/tri"
    "$tmp/decode5" 12 5 "$tmp/tri" | tee "$tmp/status"
    grep -q 'roots=4218' "$tmp/status"
    grep -q 'unresolved=0' "$tmp/status"
    head -n -1 "$tmp/tri" > "$tmp/partial"
    if "$tmp/decode5" 12 5 "$tmp/partial" > "$tmp/rejected" 2>&1; then exit 1;fi
    echo "PASS shortened proof of terminal roots rejected"
    ;;
  previous)
    cd ../previous
    python3 three/local_check.py three/local.cert
    build decode
    build decode_test
    "$tmp/decode_test"
    for f in Petrov-*.txt; do
      n=$(echo "$f" | cut -d- -f2)
      d=$(echo "$f" | cut -d- -f3 | cut -d. -f1)
      "$tmp/decode" "$n" "$d" "$f"
    done
    python3 negative.py "$tmp/decode"
    ;;
  half)
    cd ../previous
    for unit in triple_graph stripes orient6 frontier cartesian; do build "$unit";done
    "$tmp/triple_graph" > "$tmp/triple.cert"
    cmp "$tmp/triple.cert" triple.cert
    python3 triple_check.py triple.cert
    "$tmp/stripes" 6 0 remaining "$tmp/roots"
    "$tmp/orient6" 4 33221100 2>&1 | tee "$tmp/ori"
    grep -q 'graphs=36101 bad=0' "$tmp/ori"
    "$tmp/frontier" cart "$tmp/seeds" < cart4.cert
    "$tmp/cartesian" 4 "$tmp/seeds"
    xz -dc frontier.xz | "$tmp/frontier" "$tmp/roots" "$tmp/left"
    test ! -s "$tmp/left"
    ;;
  all)
    for t in metric light audit roots previous half; do bash replay.sh "$t"; done
    ;;
  *) exit 2;;
esac
echo "PASS $1"
