#!/usr/bin/env bash
set -eu
cd -- "$(dirname -- "$0")"
export LEAN_PATH="$PWD${LEAN_PATH:+:$LEAN_PATH}"
for mod in Repair Witness Profiles Circuits Trace; do lean -o "$mod.olean" "$mod.lean"; done
for i in $(seq 0 15); do lean -o "Prices$i.olean" "Prices$i.lean"; done
lean -o Sharp.olean Sharp.lean
lean Audit.lean
