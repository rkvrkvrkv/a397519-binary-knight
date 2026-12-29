# Binary Bell facets with five settings at one site

This is the verification package for the research draft by Kirill Romashov, developed with OpenAI ChatGPT. It concerns nontrivial facets of the full bipartite local polytope with binary outputs throughout. At least one site must have at most five settings. The other site can have any finite number of binary settings. The conclusion is a strict quantum violation by projective measurements on a maximally entangled pair of qubits. Marginal terms are allowed. The paper does not claim optimality of the resulting strategy.

## Verification

Run the following command using Python 3.10 or later, from this directory. Leave assertions enabled.

```sh
python3 check.py
```

All calculations use integers, including the continuous inequality bounds. The standard library suffices. No numerical optimization package is needed. The checker verifies two independent constructions of the 36 cuts, all 70,291 initial weighted sums, the recursive coverage of missing profiles, and the 1,225 additional weighted sums for individual branches. Success prints `All checks passed.` after the fifteen summaries. Repeated sums are counted at their uses in the certificate files. The mathematical arguments in the paper, including the four special cuts for seven rows, are separate from these finite computations.

For a partial run give one or more two-digit codes. For example, `python3 check.py 66 73` checks six rows with six missing profiles and seven rows with three missing profiles. The first digit counts effective settings of the party facing the five-setting party. The second digit counts missing five-bit profiles. Code 54 covers all cases with five rows and up to four profiles missing. The two-digit summaries give the comparison totals and coverage counts in the paper.

## Files and conventions

* `Bell-Five-Inputs.pdf` and `Bell-Five-Inputs.tex` contain the manuscript and source. Build the latter twice with XeLaTeX.
* `check.py` is the stand-alone verifier.
* Each gzip file `nNkK.json.gz` uses the row count N and the missing-profile bound K. Each contains the bound, the number H of other rows, the budget B and a dictionary indexed by the decimal encoding of a cut. Its optional extra dictionary holds the last checks for individual branches.
* Number the 32 vertices in lexicographic order from zero. The low set is a bit mask on these indices. In each initial check, distinct directions appear in first-occurrence order while looping over low and then high indices, retaining those with a positive entry in the difference. Negative direction indices select consecutive sorted-weight comparisons.
* Certificate kinds 0 and 1 use the sign and ternary lists, respectively. Their terms encode a direction, a mode, two test parameters, the number of initial radii set to zero when applicable, and a multiplier. Mode w tests weak order. Modes s and z use the simple estimate. Modes t and T use the optimized test with an orthant bound.
* Kinds box and small bound the optimized test over continuous boxes. Kind rows additionally prices quadratic monomials. Terms give a direction index, a test parameter divided by 60 when nonnegative, and an integer multiplier. A negative test parameter gives weak order.
* Extra keys give the row count, missing count, cut mask, missing mask, degree and active tie projection. None denotes the absence of a retained tie. The final direction order is lexicographic after adding comparisons involving the tie projection. Pair indices are lexicographically ordered pairs of distinct coordinates with the smaller one first. The checker reconstructs domains and tests every required pair dependence by exact elimination.

The numerical search is not used in verification. The supplied sums are witnesses to strict inequalities. They can be checked directly against the deterministic definitions in the paper.

## Separate implementation

From this directory, compile the box checker with a C++17 compiler supporting signed 128-bit integers, such as GCC on x86-64. The Python part still uses only the standard library.

~~~sh
g++ -std=c++17 -O3 price.cpp -o price
python3 -B second.py
~~~

Both stages run from the Python driver. Require the final PASS line after all the box tests. The last three columns in the paper’s replay table count pairs of a cut and a missing set, eligibility, and cases needing additional checks. They do not count different facets. The transcripts of the two runs are in verify.log and second.log. Both programs use the same mathematical reduction and share the certificate inputs. Testing does not replace scrutiny of the paper.

## Concrete binary facets

~~~sh
python3 -B witness.py verify six.json
python3 -B witness.py verify seven.json
python3 -B witness.py 5 regenerated.json
python3 -B witness.py verify regenerated.json
python3 -B probe.py six.json
python3 -B probe.py examples.json
~~~

The witness program also accepts a JSON array of integer rows as its first argument instead of 5. The top left entry is a constant. The remaining entries of the first column are Alice's one-site terms, those of the first row are Bob's. Other entries multiply the joint probabilities for answers (1,1). Use a loss with a lower classical bound. The script enumerates all assignments and checks tight rank, extension of every event and the final projector identities. Runtime is exponential in the total setting count. Rational numbers are stored as strings or integers.

The example with six inputs against five has classical minimum 0 and verified qubit loss −9/25. The seven against five example gives −6/25. These were found in an exploratory walk between facets. The examples, including the 128 matrices in examples.json, illustrate the algorithm and are not an enumeration of inequivalent classes. The files named iNN22 use the explicit test family in witness.py. The optional probe.py freezes all but two inputs per party to deterministic outputs. It tests, for every choice of two pairs of inputs, whether a Bell pair with rank-one binary projectors on those inputs can violate the loss, and whether a standard scaled CHSH restriction occurs. It maximizes the sum of two Euclidean norms at the endpoints or the stationary point in the inner product of the two Bloch vectors and compares squares exactly. It is not needed for the theorem. No optimality claim is made for witness.py.
