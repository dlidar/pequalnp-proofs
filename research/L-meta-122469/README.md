# L-meta-122469

The posted statement asks for a strict circuit-size saving from a single NOT. Research122469.lean proves its exact negation on the assigned 17-edge graph. The proof restricts vertices 1, 2, 3 and 5 to false, leaving a clique on 0, 4, 6 and 7. Each essential restriction consumes a binary gate even if both polarities are free. The clique requires seven binary gates. A monotone circuit uses twelve gates and agrees on all 256 inputs.

For the separate monotone minimum, form the boundary and replay the two C++20 enumerators in the research/L-meta-121426 directory of this commit. Both rule out eleven monotone gates. Their outputs are monotone11.log and independent11.log. The witness program in search12.log uses boundary masks as wire names.

```sh
python3 cases.py
c++ -O3 -std=c++20 ../L-meta-121426/src-fast.cpp -o fast
c++ -O3 -std=c++20 ../L-meta-121426/src-frontier.cpp -o frontier
./fast case8 11
./frontier case8 11
./fast case8 12
```
