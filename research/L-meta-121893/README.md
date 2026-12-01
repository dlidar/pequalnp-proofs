# Twin vertices in L-meta-121893

Vertices 0 and 1 have the same five neighbors and are nonadjacent. For every circuit size bound k and inverter bound b, the eight-input function has a circuit of size at most k+1 with at most b NOTs exactly when the seven-input quotient has one of size at most k with at most b NOTs. Pinning one essential input deletes a gate. The converse inserts an OR of the two inputs. The file Assigned.lean identifies strict saving on the quotient with the exact posted proposition.

Use the repository's pinned Lean 4.36.0 environment with PEqualNP.Defs built, and run `sh replay.sh`. The included restriction dependency is the prior fork research theorem. Audit.lean prints the axioms of 27 declarations. The question whether one inverter saves a gate remains open.

Two exhaustive integer searches give monotone minima 14 and 13 for the original graph and quotient. The lower bounds use the minimal positives and maximal negatives, which determine a monotone function. To replay both enumerations from this directory run the following.

```sh
python3 verify.py
for implementation in fast frontier; do
  c++ -std=c++20 -O3 "src-$implementation.cpp" -o "$implementation"
  "./$implementation" case8 13
  "./$implementation" quotient.case 12
done
```

The files witness.json and twin-upper.json describe 14-gate circuits. The quotient circuit has 13 gates. The verification program checks all inputs of each circuit. The Lean witness and the two integer lower-bound searches have separate verification records.
