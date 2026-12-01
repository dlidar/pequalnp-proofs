# Circuit size for L-meta-121426

The Lean proof in lean/PEqualNP/Outside/L_meta_121426.lean establishes the posted comparison, a lower bound of 11 binary gates with input and output complements free, and a 12-gate monotone construction. This directory gives the separate computational lower bound of 12 monotone gates. Both enumerators test monotone gates with arbitrary sharing on the 17 minimal positive rows and six maximal negative rows. Those rows determine the full monotone function on the Boolean cube. The enumerators are reused from research/L-meta-31116.

Run from this directory with Python 3 and a C++20 compiler.

```sh
python3 cases.py
c++ -O3 -std=c++20 src-fast.cpp -o fast
c++ -O3 -std=c++20 src-frontier.cpp -o frontier
./fast case8 11
./frontier case8 11
```
