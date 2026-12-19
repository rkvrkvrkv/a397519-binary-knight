#!/bin/sh
# Needs a standard TeX Live installation with pdflatex and latex-extra.
set -eu
cd "$(dirname "$0")"
work=$(mktemp -d)
trap 'rm -rf "$work"' EXIT
base=Digit-Products-III
for pass in 1 2; do
    pdflatex -halt-on-error -interaction=nonstopmode -output-directory="$work" "$base.tex"
done
cp "$work/$base.pdf" "$base.pdf"
