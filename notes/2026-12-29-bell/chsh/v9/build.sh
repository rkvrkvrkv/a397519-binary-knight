#!/bin/bash
set -euo pipefail
cd "$(dirname "$0")"
for pass in 1 2 3; do
    xelatex -no-shell-escape -interaction=nonstopmode -halt-on-error paper.tex > paper.build || { tail -30 paper.build; exit 1; }
done
grep -E 'Warning|Overfull|Output written' paper.build || true
