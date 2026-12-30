#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")"
export LEAN_PATH=. LEAN_NUM_THREADS=1
lean --version
mods=(SingleZero Transport Prefix Gap Components Cross Records Diagonal Pools Fork Sparse Proposal Landmarks Endpoint Switch Amplify Closure21 Joint22 Gap23 AuditProjection)
for m in "${mods[@]}"; do lean -o "$m.olean" "$m.lean"; done
leanchecker -v "${mods[@]}"
for m in "${mods[@]}"; do leanchecker -v --fresh "$m"; done
