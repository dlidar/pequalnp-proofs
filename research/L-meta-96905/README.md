# L-meta-96905 research

The six-input function has packed truth table 0xfeeaece0eee8e880. Witness.lean proves a 15-gate monotone upper bound in the project circuit model, on all 64 rows. The exact comparison of unrestricted and monotone shared circuits remains open.

## Replacing one inverted signal

Let g be any monotone function of the six raw bits. A monotone downstream decoder may see all the raw bits and the extra signal NOT g. If it computes the target, replacing NOT g by one fixed monotone signal works simultaneously for every such decoder. Repair.lean proves a general necessary and sufficient condition. Profiles.lean shows that probing g on masks 5, 6, 10, 17 and 60 suffices to choose among 32 repair formulas. Circuits.lean compiles each to at most five project gates, counting constant gates. The circuits and the selection theorem passed the pinned kernel and axiom audit.

For g equal to the sixth raw input, any universal monotone repair must be true on masks 13, 19, 22 and 26, and false on 35, 44 and 50. shared_sharp.py rules out every four-gate shared monotone circuit on these seven rows by enumerating distinct available wire sets, even with both constants free. Thus the five-gate uniform budget is sharp. The decoder after the signal is assumed monotone.

## Formula and shared-prefix computations

Compile formula.cpp with a C++17 compiler and run the executable with argument 9. Small formulas are enumerated by their truth traces on 14 minimal positives and 11 maximal negatives. Subset minima give the cheapest small operand covering a specified subproblem. At a binary root one operand has at most half of the leaves. Its positive obligations split at OR and its negative obligations split at AND. Solving all such splits proves the formula minimum is 17 leaves, or 16 binary gates.

Run caches.py and prefixes.py with the executable named formula. Each initial gate is paid separately. A formula over raw inputs and all available prefix wires pays one gate per internal vertex. Over 30 choices of one initial binary gate the minimum total is 16. Over two binary gates the minimum is 15, after identifying equivalent input relabelings and identical signal pairs. Every emitted witness is checked on all 64 inputs.

Run the executable with arguments 9 prices for the universal repair census. It enumerates all monotone functions by ordered pairs of five-input cofactors. For each g the required positives are the minimal positives where g is false and the required negatives are the maximal negatives where g is true. The reported price counts formula gates and treats constants as free. The five-gate maximum also holds with project constants as shown by Circuits.lean.

cuts.py independently minimizes monotone rectangle circuits on each of the ten unordered balanced input splits, for both choices of output polarity. Side encoders may share internal gates. The best of the twenty cases costs 18. A 13-gate general AND/OR/NOT SAT run is a separate search.

Build the Lean files using the project's pinned Lean 4.36.0 environment with PEqualNP.Defs available. From this directory append it to LEAN_PATH and compile Repair, Witness, Profiles and Circuits in that order using lean -o NAME.olean NAME.lean.

Sharp.lean proves the matching five-gate formula lower bound for the sixth raw input, using a 128-entry integer potential on seven rows. All 16 pairs of price lemmas are kernel-checked. Run bash replay.sh in the pinned project environment for the complete Lean audit. shared_sharp.py also checks shared circuits independently.

The separate unrestricted thirteen-slot SAT search returned UNKNOWN after 900 seconds.
