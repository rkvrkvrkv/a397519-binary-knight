#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
n=${1:-13}
case "$n" in
  13|21) ;;
  *) echo "Use bash verify.sh 13 or bash verify.sh 21" >&2; exit 2 ;;
esac
sha256sum --check SHA256SUMS
work=$(mktemp -d)
trap 'rm -rf -- "$work"' EXIT
g++ -std=c++17 -O3 -Wall -Wextra -Wshadow check.cpp -o "$work/check"
g++ -std=c++17 -O3 -Wall -Wextra -Wshadow check_groups.cpp -o "$work/groups"
"$work/check" "$n" list > "$work/first" 2> "$work/first.list"
"$work/groups" "$n" list > "$work/second" 2> "$work/second.list"
head -n "$((n+1))" counts21.csv | diff -u - "$work/first"
head -n "$((n+1))" groups.csv | diff -u - "$work/second"
cut -d, -f1-6,8 "$work/first" | diff -u - "$work/second"
cmp "$work/first.list" "$work/second.list"
echo "Matched all repeated-product factor pairs through length $n"
if [ "$n" = 21 ]; then
  (cd "$work" && echo '8fba19172eb6ff1ae459c84744eb7c31dec81fdddfb0fe54ce18b17b3e977248  first.list' | sha256sum --check -)
  python3 check_bases.py | diff -u bases.log -
  echo "All multi-base checks passed"
fi
