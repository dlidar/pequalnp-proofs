# L-meta-122327

A monotone 13-gate circuit computes the specified graph edge function on all 256 inputs. Two exhaustive monotone searches exclude 12 gates, allowing shared gate outputs. The C++20 enumerators in the sibling L-meta-121426 directory take case8 and the budget as arguments. Run cases.py to regenerate the table of minimal positive and maximal negative inputs.

Research122327.lean checks the circuit and proves that every exact circuit needs at least eleven binary gates even with both polarities free. The proof restricts to vertices 0, 4, 5 and 6, on which the function is the two-of-four threshold. This first lower bound narrows a possible strict saving to exactly eleven binary gates and one inverter. Conditional.lean then reduces that case to the six-input exclusion below.

witness.json contains the 13-gate circuit. In synthesis.py, a candidate is checked on all 256 inputs. The 1,200-second SAT run returned UNKNOWN.

Two independent enumerators also excluded nine binary gates with free complements on the induced six-vertex graph 0, 1, 4, 5, 6, 7. Each of the other two vertices is essential and can be pinned false. Together these checks give a computational lower bound of twelve binary gates for the original graph, ruling out a 12-gate improvement using one NOT. The six-input exclusion has been computationally replayed. Its unconditional Lean kernel certificate remains outstanding.

core.cpp and cores.py test five-variable restrictions. core6.cpp and cores6.py test six-variable restrictions. independent-core.cpp repeats the successful six-variable check using the edge list core-edges and budget 9. It stores the numerically smaller polarity of each wire and compares all target-opposite input pairs. The first program keeps wires zero on the empty input and computes opposite-class collisions using 64-bit masks. The input wires are essential. Binary gates combine two live outputs, with each operand either retained for reuse or dropped after its last use. Intermediate constants, copies and complements of already available outputs can be bypassed for free in this model.

An explicit ten-gate monotone circuit computes the six-input restriction on all 64 inputs. Its source is SixUpper.lean. Combined with the external lower certificates, this gives exactly ten binary gates on the six inputs even with free complements. MINORS.md describes a second proof route using five-input restrictions and includes replay instructions.
