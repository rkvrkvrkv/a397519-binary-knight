#!/bin/sh
set -eu
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
cxx="${CXX:-c++}"
"$cxx" -std=c++17 -O3 petrov.cpp -o "$tmp/replay"
"$cxx" -std=c++17 -O3 swaps.cpp -o "$tmp/solve"
"$cxx" -std=c++17 -O3 lex.cpp -o "$tmp/lex"
for name in cert/*.txt;do
  stem=$(basename "$name" .txt)
  n=$(echo "$stem" | cut -d. -f1)
  d=$(echo "$stem" | cut -d. -f2)
  "$tmp/replay" "$n" "$d" verify "$name" 2>"$tmp/$stem.log" || { cat "$tmp/$stem.log"; exit 1; }
  python3 count.py "$tmp/$stem.log"
done
for name in cert/*.lex;do
  n=$(basename "$name" | cut -d. -f1)
  "$tmp/lex" "$n" "$name"
done
python3 test_swaps.py "$tmp/solve"
python3 check_products.py
