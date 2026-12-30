#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
tmp=$(mktemp -d)
trap 'rm -rf "$tmp"' EXIT
if (($# == 0)); then set -- Uniform Power Technical Neighbour; fi
for doc in "$@"; do
  pandoc --from=markdown --standalone -V papersize=a4 -V fontsize=10pt -V geometry:margin=22mm \
    -V mainfont="Noto Serif" -V sansfont="Noto Sans" -V monofont="DejaVu Sans Mono" \
    -V mathfont="Latin Modern Math" -H style.tex "$doc.md" -o "$tmp/doc.tex"
  rm -f "$tmp/doc.aux" "$tmp/doc.toc" "$tmp/doc.out"
  for pass in 1 2; do
    (cd "$tmp"; xelatex -halt-on-error -interaction=nonstopmode doc.tex >out || { tail -30 out; exit 1; })
  done
  grep -Ei 'overfull|missing character|undefined references' "$tmp/doc.log" || true
  cp "$tmp/doc.pdf" "$doc.pdf"
  pdfinfo "$doc.pdf" | grep -E 'Pages|File size'
done
