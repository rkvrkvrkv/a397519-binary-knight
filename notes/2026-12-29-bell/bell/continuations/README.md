# Further Bell manuscripts and reproducible checks

These are working papers for independent verification. Kirill Romashov initiated and directed the research. ChatGPT contributed to proofs, computations, verification and drafting. The archive makes no claim of priority or external refereeing.

* Start with **Bell-Five-Row** for the four-by-three problem. **Bell-Six** is a necessary condition for a possible obstruction with six representatives. The masks subdirectory records a separate earlier test involving five live labels on the opposite side.
* Start with **Bell-Prism** and **Bell-Cube** for outcome profiles (2,3,4) and (3,3,3). Read **Bell-Pairs**, **Bell-Triad** and **Bell-Support** alongside the latter. Four333.tex is included by Bell-Support.tex.
* For a binary party with any finite number of settings, read **Bell-Widths**, **Bell-Frontier** and **Bell-FourFour** in that order.
* **Bell-Linear**, **Bell-Interval** and **Bell-Universal** concern Schmidt-number witnesses. Their extraction guarantees refer to the score constructed in each article. They do not give a CHSH threshold.

## Reproduction

Run the following in this directory with Bash, Python 3.11 or later, NumPy and GNU C++17. Keep assertions enabled. A local temporary directory holds the binaries. The full prism enumeration may take many minutes. The checkers use the supplied certificates offline. Search modes for generating new certificates, including the optional --find branch in mixed333.py, are outside this release.

~~~bash
set -eu
unset PYTHONOPTIMIZE
work=$(mktemp -d)
run_cpp() {
    g++ -std=c++17 -O3 -march=native -ftrapv "$1.cpp" -o "$work/$1"
    "$work/$1"
}
(
    cd four-by-three
    python3 -B five.py
    run_cpp audit5order
    python3 -B masks/row8.py masks/survive8.json
    python3 -B masks/row8.py masks/masks8.json
)
(
    cd profiles
    python3 -B check.py
    python3 -B triple_score.py
    python3 -B independent_cube.py .
    python3 -B short333.py
    python3 -B mixed333.py
    python3 -B check_widths.py
    python3 -B check_frontier.py 22 --all
    python3 -B check244.py
    run_cpp support333
    run_cpp cones333
    run_cpp private
    run_cpp prism
)
(
    cd dimension
    python3 -B linear_check.py
    python3 -B interval_check.py
    python3 -B universal_check.py
)
~~~

Expected outcomes include zero globally admissible orders in the five-representative test, zero surviving mask classes on both input lists, 24,444 certificates in the frontier test, 16,717 in the (2,4,4) test, zero survivors in private.cpp and final maxima 9 and 15 with zero five-cliques in prism.cpp. The two mask lists overlap. Those two commands test the supplied lists directly. The generation mode with no input is separate.

A pass can check arithmetic and exhaust finite cases subject to the reductions in the papers. The dimension examples exercise particular ranks. The claims for arbitrary ranks rely on analytic arguments. None of these programs verifies the entire proof in a proof assistant.
