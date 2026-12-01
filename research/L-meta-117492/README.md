# L-meta-117492

Audit.lean proves the negation of the assignment by applying neoallen's proof of the positive twin, L-meta-117491, from open-goat/pequalnp-proofs PR #126538, commit e9b53a473b1568c1df6b42a26ec2d0dc61f1c138. For replay, obtain lean/PEqualNP/Outside/L_meta_117491.lean at that commit, compile it as L_meta_117491.olean in this directory under the pinned Lean project and put this directory on LEAN_PATH for Audit.lean.

witness.py independently checks the twelve-gate monotone circuit on all 256 inputs. Both exhaustive monotone searches rule out eleven gates. Their C++20 sources are in the sibling L-meta-121426 directory. Run cases.py to regenerate case8 and pass the case file and budget 11 to either enumerator. These computational lower bounds are separate from the Lean audit.
