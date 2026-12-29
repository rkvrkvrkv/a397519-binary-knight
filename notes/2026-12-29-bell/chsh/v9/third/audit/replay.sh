#!/bin/sh
set -eu
export OPENBLAS_NUM_THREADS=1
cd "$(dirname "$0")"
python3 scalars.py
python3 angle_bound.py
python3 check.py
g++ -O3 -std=c++17 bern.cpp -lgmpxx -lgmp -o bern_packed
python3 fast.py
python3 exterior.py
python3 certificate.py
