# A minimum-order obstruction

[Working paper](Petrov-Ten.pdf) · [Typst source](Petrov-Ten.typ)

Here order means the total number of vertices. The class consists of positive-degree biregular bipartite multigraphs, allowing parallel edges. The paper does not minimize the number of edges. For related obstructions and scope, see page 6.

Run `bash check.sh` from this directory. The script uses Python 3.10+ with its standard library, Bash, g++ with C++17, cmp and a temporary directory. No network access is needed. The two enumerators must reproduce the archived logs including all 155 lengths. A successful run ends in `PASS ten`.

- Proof/ten.py and Proof/independent.cpp enumerate the 231-edge example. Proof/compare.py compares their conventions at length 77 and the remaining lengths.
- Proof/hallcert.py checks the finite Hall inequalities in the minimum-order argument.
- Proof/strict.py and Proof/strictcheck.py use the same geometric subdivision with two ways of handling the final linear systems. Proof/constructive.py and Proof/positive.py check the positive examples.
- Proof/swaps77.py validates an explicit one-round solution on 77 owners and 33 colours. The generated list must agree with Proof/Swaps77.csv.

These checks support the mathematical arguments in the paper. They are not a formalization of the entire proof.

