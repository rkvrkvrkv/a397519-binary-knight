# From the first violation to the quantum optimum

Research draft by Kirill Romashov, developed with OpenAI ChatGPT. Independent review is needed. The current PDF and its single-file XeLaTeX source are Bell-Sharp.pdf and Bell-Sharp.tex. See the revision notes below. Compile twice with XeLaTeX.

## What to check first

For every n ≥ 2 two explicit affine scores with rational coefficients have the form t² − F. Any strict violation certifies Schmidt number at least n. The maximum self-tests the rank-n maximally entangled vector and the measurements. The two parties each have four binary or three ternary settings. For n ≥ 3 the sign threshold under variation of t in (0,1/2] is determined by the two endpoint theorems. At n = 3 the ternary endpoint is itself 1/2, so the converse beyond this endpoint is outside the stated interval. Constants for robustness are asymptotic in n with unnormalized F as written in the paper. No finite-sample confidence guarantee is asserted.

1. Section 3 transfers a trace-norm obstruction on finite-dimensional projections to all bounded Schmidt number strategies. Both proofs depend on the separation of the initial reference segment in the decreasing Schmidt list.
2. Section 4 removes the skew to rule out accidental equality below the target dimension. Check the support of the moving cutoff and the summation over the two parities. The dimension exponent 3/2 is sharp for this binary score, with a matching example at rank n+1.
3. Sections 5 and 6 give the ternary complement argument, seven auxiliary comparisons and the weighted trace identity. The two orientations, cancellation at the ideal tuple, and singular value estimates are the central parts of the extraction argument.

The local optimizer is unique. These functionals do not establish anything about nontrivial local facets, which are the subject of the companion manuscript on Problem 26.B.

## Reproduction

Run from the extracted directory with Python 3.10 or later. Assertions must be enabled. The following calculations use only the standard library and exact arithmetic.

~~~sh
python3 -B first.py --example 3 --out rerun.json
python3 -B first.py --through 512 --ternary 128
python3 -B endpoints.py 128
python3 -B sharpness.py 512
python3 -B ternary_balanced_check.py 1024
python3 -B ternary_balanced_quad_check.py
~~~


* first3.json gives both ideal probability tables at n = 3. The four indices of joint are Alice's input, Bob's input, Alice's output and Bob's output, starting at zero. Divide each marginal count by n. Fractions are exact strings or integers. first.py uses recurrence primitives from ternary.py. The latter is a shared module from earlier work. Its separate command line tests different examples.
* first.log contains 511 binary targets with 130,816 deterministic pairs and 127 ternary targets with 92,583 deterministic pairs. For each n the test checks normalization, probabilities, consistency, local optimality, and the ideal value. The binary swaps are checked using their squared moduli.
* endpoints.log checks 755 rank-(n−1) examples on and around the displacement boundary. sharpness.log tests the binary rank-(n+1) constructions. The code checks the stated examples, without optimizing over unknown quantum devices.
* ternary_balanced_check.log records 8,184 tuples, 55,242 identities and 745,767 local pairs using an integer implementation. The last count overlaps the runs of first.py.

Two further optional calculations use third-party libraries. SymPy checks the rank-six target and seven comparisons in rational, generally nonorthonormal coordinates. NumPy tests the numerical identities in the spectral argument. Floating-point tolerances are used only for the latter.

~~~sh
python3 -B ternary_balanced_matrices.py 6 rerun6.json
OPENBLAS_NUM_THREADS=1 python3 -B ternary_balanced_quad_check.py --matrices 12
~~~

Compare the output with ternary_rank6.json, ternary_balanced_matrices6.log and ternary_balanced_quad_check.log. Numerical rounding can vary. The proof for all dimensions uses neither finite sampling nor floating-point computations.

## Revision of 28 December

Bell-Sharp.pdf supersedes Bell-First.pdf in this directory. The binary and ternary coefficients in these two files agree. The earlier treatment of the ternary upper bound is retained for comparison. Cite the revision for the improved O(n^(3/2) sqrt(F)) estimate also in the ternary scenario. Sections 7 and 8 are additional to the earlier draft. All constants depend on the explicit normalization of each score. Section 7 concerns the state alone for pure bipartite inputs. Section 8 does not assert robust extraction of every individual measurement in a combined test.

In Section 7, scrutinize the irreducible rank counts in both fixed-input optimization arguments. The truncated convex trace function gives the estimate on every Schmidt prefix, including prefixes that split degenerate eigenspaces. The two affine lower supports in the block variance argument suffice for the exact constant because the squared normalized distance is bounded by a convex function of that variance. Attainment is checked separately.

In Section 8, inspect the two marker ranges when bounding the leakage on the filtered vector and the simultaneous irreducible decomposition for arbitrary mixed inputs. The sparse sequence is an asymptotic existence result. Its constants and absolute sizes are very large. Only the displayed class of weighted marker scores has a matching coefficient lower bound.

~~~sh
python3 -B ternary_synchronous_check.py
python3 -B binary_maxent_check.py 128
python3 -B pure_state_check.py
python3 -B lcm_chain_check.py
python3 -B lcm_compare.py
python3 -B combine.py 5 7 8 9 11 13 --out replay.json
python3 -B combine.py 5 7 8 9 11 13 --weighted --out replay-weighted.json
~~~

Compare the last two files with simultaneous.json and weighted.json respectively. The programs use exact arithmetic internally. A decimal summary is printed for readability. For the simultaneous test, input 1 in the coefficient matrix denotes the extra marker, index 0 the constant. The remaining indices are grouped by component. Each ideal group can be embedded separately on the same maximally entangled vector. No coefficients link different ordinary groups. The alternative implementation lcm_weighted.py emits only the small matrix blocks.

The further diagnostics below use NumPy and check finite examples of the operator estimates. They do not prove the uniform theorem.

~~~sh
OPENBLAS_NUM_THREADS=1 python3 -B ternary_heat_check.py 16
OPENBLAS_NUM_THREADS=1 python3 -B ternary_covariance_check.py 7
~~~

