# Bell inequalities and dimension witnesses

Research drafts for independent verification, 27 December 2026. Kirill Romashov initiated and directed this work. OpenAI ChatGPT was used extensively to develop proofs, run computations, check arguments and prepare the manuscripts. Neither external refereeing nor priority verification has been completed. No experimental data are claimed.

## Recommended reading

The one-page Bell-Overview.pdf is a map. All manuscripts and matching XeLaTeX sources are in papers/. Run XeLaTeX twice on a source to resolve references. The short and long threshold manuscripts overlap. The trial appendix repeats a bound from the long manuscript to make the statistical result self-contained.

| Manuscript | Main statement | Where to check |
|---|---|---|
| Bell-Threshold | Exact window 1/N < η ≤ 3/(3N−2) for the least violating Schmidt number to equal N, for N ≥ 3. | Sections 2–3 prove the original near-threshold conjecture on a subinterval. Section 4 reduces the sharp endpoint to a Gram inequality. Section 5 proves it, including the unbounded case. |
| Bell-VPB | Extended version with a universal two-qubit cutoff, cubic onset for rank N−1, quadratic unrestricted onset and stability. | Inspect the rank-one reductions, singular limits and the order of the two asymptotic limits separately. |
| Bell-Trials | Optimal leading trial count for testing the sign of the tilted functional. Six qutrit protocols. | The lower bound tests against the entire nonpositive-score quantum null. It need not hold for a null restricted to low Schmidt number. The finite plans use every trial and a preselected test. |
| Bell-Concurrence | Exact pure two-qubit maximum of ordinary I3322 as a function of concurrence. Mixed entangled states satisfy a strict bound. | Check the boundary of the angle domain, the interior inequality and the common Schmidt bases in the equality argument. No unrestricted maximum is claimed. |
| Bell-Dimension | Two settings per party, N outcomes. Every strict violation requires Schmidt number ≥ N and uses every outcome. | Check the fixed integer certificates and the analytic argument transferring them to arbitrary N. These inequalities are nonfacets. The separate price-4 example for N=5 concerns outcomes only. |
| Bell-Facets | Two-qubit violations for 2 by n, 3 by 3, and sparse supports with one possible exception through fourteen interacting cells. | The support is the set of coefficient tables with a nonzero rectangular difference. The exception is a complete 3 by 4 support with equal even weights on the primitive scale. |
| Bell-3x4 | Four settings for Alice, three for Bob. One Alice alphabet of size ≤ 4 or one Bob alphabet of size ≤ 5 suffices. | No restriction on the other six finite alphabets or arithmetic scale. |
| Bell-Five-Eight | One row with exactly five active answers and a column with ≤ 8 live labels suffices. | Analytic through seven. The last step for eight uses 20 certified Boolean contradictions. Use Bell-3x4 for smaller active sets. |
| Bell-Nine-Pair | Five active answers in one row and at most nine live labels in each of two columns suffice. | Read after Bell-Five-Eight. Of 578 screened lists, 577 are excluded. List 960 has forced maxima by a further certificate. A last certificate excludes two such columns simultaneously. Realizability in just one remains open here. |
| Bell-Binary | Necessary outcome profiles for a putative counterexample with D=2. | Count after merging duplicates. Sorted row sizes must dominate (7,7,7,8), column sizes (9,9,10). D measures coefficient oscillation on the primitive scale. |
| Bell-Game | Exact value for the displayed binary identity game in arXiv:1408.0993v2, page 5. | The two-qubit realization concerns that particular table. Compare the earlier functional and self-testing result cited in the text. |

The full bipartite problem 26.B and unrestricted 3 by 4 remain open in these drafts. The results on dimensions address different questions.

## Reproduction

Use Python 3.10 or later with assertions enabled. Use a standard C++17 g++ compiler for the seven-answer calculation. Run from the extracted directory. The supplied scripts require no network access or external SAT solver.

    python3 -B replay.py --check-files
    python3 -B replay.py --core
    python3 -B replay.py
    OPENBLAS_NUM_THREADS=1 python3 -B replay.py --nine --numerics

The first command verifies the listed bytes before any edits. The core suite uses the standard library and C++17. The default adds SymPy, mpmath and NumPy checks, some of them numerical. The last command adds the longer nine-label replay and illustrative SciPy optimization. To check the nine-label certificates alone run python3 -B tests/nine/nine.py then python3 -B tests/nine/nine-table.py then python3 -B tests/nine/nine-two.py. For the trial plans run python3 -B tests/trials/check_trials.py. Its --help describes the conservative product evaluation from observed counts. All trials, including unscored events, must be included in the total.

Old run logs have been omitted. Rounding and the results of numerical optimization may vary by platform. The exact verifiers use rational or integer arithmetic. The C++ programs for eight-label proof search are optional. The Python verifier reconstructs each formula and checks every inference by unit propagation. Likewise, the larger nine-label proof is read directly from its gzip stream.

A successful replay checks the supplied identities, explicit strategies and combinatorial certificates. It cannot certify that the hypotheses imply every clause, validate the analytic proofs, establish priority or substitute for peer review. In particular, the seven-, eight- and nine-label calculations concern different reductions. The last two use active answers and live labels, while the first uses the primitive D=2 normalization.


The nine-label proof stream is distributed in five binary parts. The checker joins them in memory and checks SHA-256 52f9bad59476ef72576306aa7cace2db3237ca76c19818445d96c386504e8abe before decompression. No separate assembly step is required.
