# Five-input restrictions for the six-input lower bound

Nine binary gates with arbitrary wire complements do not suffice for the induced six-input graph in core-edges. This certificate uses restrictions of the first few gates. Every leaf tests a function of five ordinary inputs. Run `bash minor-replay.sh` with C++20 and Python 3 to regenerate and independently replay the complete tree. This is an external integer certificate.

Choose a smallest circuit and take a topological ordering. After allowing free complements, every binary gate is an AND of two signed earlier wires, up to output polarity. A gate giving a constant or a copy of either polarity of an available wire can be removed. Every other gate output must be consumed later or be the circuit output.

Thirty-five of the sixty possible signed first gates are excluded by fixing one operand or identifying the operands with equal or opposite values. These restrictions turn the first gate into a raw wire, its complement, or a constant. In the constant case a subsequent consumer also simplifies, since the restricted target is nonconstant.

For a longer prefix, fix one original input to a constant. Supply all restricted prefix outputs to the suffix as additional free signals. If the prefix did not read the fixed input, an essential input must have a suffix reader which now simplifies. A suffix gate also simplifies if a terminal prefix wire becomes constant and was never read elsewhere in the prefix. Either condition saves one gate. The external verifier allows any subset of available wires to be used or omitted and both polarities at no cost.

| Prefix gates | Tested legal extensions | Excluded at this depth | Surviving |
| --- | ---: | ---: | ---: |
| 1 | 60 | 56 | 4 |
| 2 | 308 | 293 | 15 |
| 3 | 1470 | 1436 | 34 |
| 4 | 4110 | 4070 | 40 |
| 5 | 5792 | 5784 | 8 |
| 6 | 1384 | 1384 | 0 |

The second verifier reconstructs the circuit truth tables, target cofactors, legal branches and residual budgets from the graph alone. It checks 2,129 distinct leaf problems, canonicalizes each wire by the smaller polarity, uses its own last-use search and tests candidate live wires against every opposite-label input pair. No signed prefix survives. The unconditional Lean proof still requires a kernel certificate for the six-input lower bound.
