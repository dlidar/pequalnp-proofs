#!/usr/bin/env bash
set -euo pipefail
# Run in this folder with the pinned project's lake environment already active.
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
python3 generate-blocks.py
python3 refine-blocks.py
python3 assemble.py
for mod in Witness Shared MonotoneFormula CachedExample Core Orientation Force Fast Fast9 State Frontier Framework Blocks; do
  lean -j1 -o "$mod.olean" "$mod.lean"
done
while read -r mod; do lean -j1 -o "$mod.olean" "$mod.lean"; done < block-order
for mod in InverterCases RealInverters Joined Exact Audit; do lean -j1 -o "$mod.olean" "$mod.lean"; done
