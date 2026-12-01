#!/bin/sh
set -eu
proofdir=$(CDPATH= cd -- "$(dirname -- "$0")" && pwd)
cd "$proofdir/../../lean"
libpath=$(lake env python3 -c 'import os; print(os.pathsep.join(os.path.abspath(d) for d in os.environ["LEAN_PATH"].split(os.pathsep) if d))')
export LEAN_PATH="$proofdir:$libpath"
leanbin=$(lake env which lean)
cd "$proofdir"
for m in PEqualNP/Research/L_meta_3865_restriction Pin Essential Lift Shift Bridge Upper121893 Assigned Audit; do
  "$leanbin" -o "$m.olean" "$m.lean"
done
python3 verify.py
