#!/bin/sh
set -eu
cd "$(dirname "$0")"
lean --version
lean Switch.lean
python3 --version
python3 check_switch.py
