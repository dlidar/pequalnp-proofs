# Promise table 16133349

The two independently constructed eleven-gate circuits implement rows 5, 7, 11, 12 and 15 on one active row and one active column. In each row mask, column zero is the least significant bit. One construction is a formula. The other uses internal fanout. Both pass validate.py. Witness.lean establishes fan-in, backward references, size and agreement on all 25 inputs in Lean 4.36.0.

solve.cpp enumerates active wires on the 25 cells. A circuit with k further gates and t NOT operations can use at most k+1-t currently active wires. A positive and negative cell must be separated by an active wire. When no NOT remains, the positive cell must have a 1 and the negative cell a 0 on that wire. The program enumerates every viable initial subset and binary or unary operation, allowing either consumed operand to remain live. It found no solution through ten gates. At eleven it found the second witness. formula.py independently enumerates the smaller operand of a binary formula root and recursively checks the required positive and negative rows of its other operand.

Core.lean specializes the live-wire compilation from the earlier Mask5087 proof, derived from upstream L-meta-7277. Lower8.lean proves that eight gates cannot suffice, for arbitrary fan-in-at-most-two circuits, including NOT. This checkpoint contains a computational exact minimum of eleven. The final kernel exclusion of ten gates is pending.

To replay the checked Lean results, place these sources together in the pinned project environment with PEqualNP.Defs.Represents available. Add the source directory to LEAN_PATH. Run lean -o Core.olean Core.lean, lean Lower8.lean and lean Witness.lean. For the independent computations run g++ -O3 -std=c++20 solve.cpp -o solve, ./solve > solve.log, python3 formula.py and python3 validate.py.

Fast9.lean now excludes all circuits of at most nine gates in the pinned kernel. Orientation.lean proves that a tight live-wire computation admits a single polarity per wire. Force.lean turns that necessity into a bit-mask test, and Fast.lean proves the accelerated search complete. The exact-value assembly was type-checked conditional on the ten-gate exclusions, and CheckIndices.lean verifies that the 66 starting configurations cover every case.

The ten-gate kernel replay is in progress. Run bash replay.sh in the pinned Lean environment to regenerate the 66 root files and the single-file candidate. Audit.lean is generated from the posted template. An unconditional exact-value result requires the completed assembly and successful audit.

Shared.lean also kernel-checks the second eleven-gate construction and its exact one-inverter profile. This revision uses lists throughout the finite case replay so that every operation reduces in the Lean kernel. The exact-base project's plain-file checker accepted the generated source shape. The unconditional ten-gate exclusion still requires all 66 root proofs and their final assembly.

The exact monotone formula minimum is 14 binary gates. MonotoneFormula.lean checks the upper witness on all 25 cells. The formula enumeration and the independent Karchmer–Wigderson protocol search both exclude 13 gates. The latter verifies the signed weight bound on every legal leaf rectangle, then enumerates both row and column splits with integer budget allocations. Its 14-leaf exclusion visits 630037 subproblems. Reproduce with:

```sh
python3 monotone-formula.py
g++ -O3 -std=c++20 protocol-bound.cpp -o protocol-bound
./protocol-bound < protocol.dat
```

The ten-gate unrestricted kernel replay now uses smaller slices on expensive roots. The project file guard passed the regenerated single-file candidate. Slice sizes are scheduling hints. The kernel checks each slice and the joins.

Lean checked that any circuit of at most ten gates for this table would give a live computation with at most one inverter. InverterCases.lean assembles every initial state with at least two inverters. RealInverters.lean applies that result to the posted representation predicate. The computation may discard unused gates.

Allowing a single AND or OR of two raw inputs to feed an otherwise unshared monotone formula still gives a minimum of 14 total gates. Across the 70 nonconstant, new preprocessing signals, 21 have minimum decoder size 13 and 49 have minimum decoder size 14. one-cache.cpp computes the exact decoder costs, and verify-caches.py independently evaluates the 70 reported formulas on all 25 inputs. CachedExample.lean checks a matching construction.
