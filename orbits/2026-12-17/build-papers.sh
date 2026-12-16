#!/usr/bin/env bash
# Build in a separate directory. Do not change the distributed reference PDFs.
set -euo pipefail
cd "$(dirname "$0")"
dest=${1:-build}
mkdir -p "$dest"
for src in */Orbit-*.tex; do
    engine=pdflatex
    case "$src" in local/*|count/*) engine=xelatex;; esac
    name=$(basename "$src" .tex)
    for pass in 1 2; do
        "$engine" -file-line-error -interaction=nonstopmode -halt-on-error -output-directory="$dest" "$src" > "$dest/$name-$pass.txt" || {
            tail -30 "$dest/$name-$pass.txt"
            exit 1
        }
    done
    grep 'Output written' "$dest/$name-2.txt"
    if grep -Ei 'Overfull|Missing character|undefined references|undefined citations' "$dest/$name-2.txt"; then
        exit 1
    fi
done
