#!/usr/bin/env bash
set -eu
project=$(cd "${1:?pass the project checkout containing lean/lakefile.toml or lean/lakefile.lean}" && pwd)
here=$(cd "$(dirname "$0")" && pwd)
cd "$here"
python3 extract.py "$project/lean/PEqualNP/Outside/L_meta_1433.lean"
cd "$project/lean"
export LEAN_PATH="$here:$(lake env printenv LEAN_PATH)"
lean_bin=$(lake env which lean)
cd "$here"
for module in Elimination Live1433 Four Drop Rows Target Edges Expression Symbolic Lower Result Audit; do
  "$lean_bin" -o "$module.olean" "$module.lean"
done
