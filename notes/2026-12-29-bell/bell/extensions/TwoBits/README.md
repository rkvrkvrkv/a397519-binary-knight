# Two binary measurements and a third with arbitrary outcomes

Research draft by Kirill Romashov, developed with OpenAI ChatGPT. Independent review is requested. The analytic proof does not depend on these examples. Compile the source twice with XeLaTeX.

## Scope

For the bipartite problem, one party has two binary measurements plus a third with any finite number of outcomes. The other party has any finite numbers of settings and answers. All nontrivial local facets, including all marginal coefficients, admit a strict violation on a maximally entangled pair of qubits. Zero effects are allowed. The conclusion concerns some strict violation. There is no claim of an optimum in dimension two. Please examine the two axis partitions in Section 5 and the comparison of the exceptional links across layers in Section 6.

## Exact constructive check

Use Python 3.10+ and its standard library with assertions enabled.

~~~sh
python3 -B construct.py verify bits*.json multi*.json
python3 -B construct.py multi7.json new.json
python3 -B construct.py verify new.json
~~~

Supply a JSON object with the fields alice, bob and matrix. The first two are lists of outcome counts, with Bob's measurements ordered [2,2,b]. Encode each party's deterministic answers by a leading 1 and then the indicators of answers 1 through d−1 at each setting, omitting answer zero. The rectangular integer matrix is evaluated on these two columns as x^T M y. The program finds the minimum and computes the exact rank of the evaluation rows on all tight words. It rejects positivity cases by checking that every event occurs on some tight word. It then uses exact symmetric elimination on the two-word quadratic form, followed by rational slopes for the real qubit vectors. It stops after at most forty successful directions for a choice of witness. Runtime is exponential in the input description. The code is intended for small instances.

Each record stores the two words, slopes and all real symmetric two-by-two projections in the order (00,01,11). The verification command recalculates the classical bound, rank, event extensions, projector identities and the loss on the maximally entangled qubit pair. The displayed negative loss is a witness. It need not minimize the functional.

## Examples

The six bits files have five binary measurements against [2,2,b] for b from 3 to 8. Some have inactive settings. The two multi files use [3,3,2,2] against [2,2,3] or [2,2,7]. For the latter, 93 tight assignments span a linear space of dimension 62 including the constant coordinate. Its loss has classical minimum zero and the supplied strategy gives −416/2525. The initial facet candidates were found with numerical linear programming. Neither their origin nor the solver is used by verification. No assertion is made that the examples represent new equivalence classes or a classification.
