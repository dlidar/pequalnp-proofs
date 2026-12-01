# Six-input certificate replay

Conditional.lean proves that exclusion of nine signed binary gates on the six remaining inputs implies the exact negation of L-meta-122327. Its axiom audit passed. Strong.lean discharges candidate live-wire states whenever a positive and a negative input cannot be distinguished. Step.lean uses this test to certify one layer of a search.

The original graph is restricted by pinning vertices 2 and 3 false. The 64 rows of the six-input restriction all appear in the 128-bit Lean encoding. Each of the two discarded inputs costs at least one binary gate, so a lower bound of ten for the restricted graph suffices. The two external enumerators independently excluded nine. A final Lean replay also has to certify all 64 possible first-gate states and assemble them with the posted statement.

To regenerate the local modules, run splitcore.py and assemble.py. The exact statement is supplied in statement.json. In the pinned Lean 4.36.0 project, compile Conditional.lean, Strong.lean and Step.lean in order, then the generated Part*.lean modules and Final.lean with these directories on LEAN_PATH. replay-parts.py is the local on-lease runner. Only a completed Final.lean and exact axiom audit constitute the unconditional kernel exclusion.
