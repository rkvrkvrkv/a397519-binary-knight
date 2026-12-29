# Bell inequalities before the CHSH extraction project

This guide follows the proof dependencies and successive refinements in the recovered drafts. The three collections inside bell/ are foundations, extensions and continuations. Treat all results as working claims offered for review. Kirill Romashov initiated and directed the work. ChatGPT contributed to the proofs, programs, computations and text. Historical priority and independent external peer review remain unconfirmed.

## The facet question

The bipartite part of [Vienna Problem 26.B](https://oqp.iqoqi.oeaw.ac.at/bell-inequalities-holding-for-all-quantum-states) asks whether every nontrivial facet of the full local polytope admits a strict quantum violation. The behavior coordinates include marginals. Single-event positivity is excluded. Proving existence of a violation leaves the optimal quantum value undetermined. **The unrestricted question and the full three-by-four case remain open in these manuscripts.**

The notation below fixes four Alice settings as rows and three Bob settings as columns. Interchanging the parties explains the names three-by-four and four-by-three. Outcome counts, setting counts and the coefficient scale are three distinct parameters. For a loss normalized to classical minimum zero, a tight word is a deterministic assignment attaining zero. In the integer arguments, D is the largest absolute rectangular difference after primitive normalization of the losses. Elsewhere the loss is divided by that maximum to set the width to one. D is unrelated to the local Hilbert-space dimension.

## Four rows and three columns

1. **Bell-Facets** in foundations covers two settings against any finite number, three against three and a sparse-support range. A complete four-by-three support is the exceptional shape in the latter range. **Bell-3x4** gives a strict violation if one row has at most four answers or one column has at most five labels. The other six alphabets may be arbitrary finite sets.
2. **The 142 cases.** The archived calculation retained 142 out of 430 mask classes for a row with eight answers in a reduction with five live labels in a column. The final combinatorial test rejects all 142 and also the whole supplied 430-class list. Both replays are in continuations/four-by-three/masks. The lists overlap. This subcase allowed arbitrary coefficient width. It gives no exclusion of eight answers with arbitrary opposite columns. The later small-column method superseded this calculation.
3. **Five active answers.** Bell-Five-Eight and Bell-Nine-Pair in foundations imposed additional conditions on one or two columns. The later Bell-Five-Row in continuations removes those conditions. The intermediate study of a single nine-label column is omitted because it is unnecessary for the improved theorem.
4. **Five representatives at a single row.** Call an event positive if it lies on a diagonal attaining the global positive rectangular difference. Choose a row Z. Suppose a set S of at most five of its answers suffices to extend each positive event outside Z to some tight word with its Z answer in S. Then real projective measurements on a maximally entangled pair of qubits or qutrits give a strict violation. Zero effects are permitted. In particular a row with at most five actual answers suffices, as does a row with at most five active answers. All other alphabets are unrestricted and finite. No integer width assumption is needed.
5. **Six representatives.** Bell-Six proves a necessary condition under failure of these qubit and qutrit tests. For each of the three columns some ordered pair of labels must give a contrast of full width on S with a unique maximizer there. Consistency across all columns is unresolved.

### Checks on the latest five-answer argument

Every event extends to a tight word because the given facet differs from event positivity. The real qubit rotations have potentials 6 and 0 at the chosen cell, 2 on the other rows and 3 on the other columns. The equality 36 = 2·9 + 3·4 + 6 forces all eleven other differences to be −1 whenever the chosen difference is +1 and the test fails. For an event of both signs the qutrit rotation has a cubic coefficient of absolute value at least (216 − 54 − 24 − 6)/3 = 44. One sign of the rotation then gives a violation.

The combinatorial part must use a fixed tight extension for each positive event outside Z, independently of which opposite event is paired with it. The resulting comparison of three coordinates forces the five-point case and the ten low-pair patterns. For the propagation step the graph of disjoint two-subsets of five points is connected. Backtracking permits walks of length at least two, so every final column can be reached by successive changes of column. The final weak order of the five shifts must work simultaneously for the different choices of the marked triangle. The Python check retains 18 orders in one local star case. Those local possibilities cannot satisfy all the triangles. A second C++ check enumerates the order patterns and assignments directly and finds zero global possibilities. Both checks were rerun. These checks complement a reading of the analytic argument and leave it open to further independent scrutiny.

### The separate width-two branch

Bell-Binary in foundations gives necessary sorted profiles at least (7,7,7,8) for rows and (9,9,10) for columns after the stated identifications at D = 2. Thus a column of eight labels is already excluded there. An eight-answer **row** is a different question.

Later working notes report exclusion of seven answers in any one row at D = 2. A further conditional count when **all four rows have exactly eight answers** gives M ≥ 15, where M sums the counts of row-answer pairs with complementary allowed label sets in a column over row pairs and columns. This still allows eight-answer rows. The long dependent seven- and eight-answer chains have not received a full fresh audit for this release. They are historical leads only and their manuscripts and bulk search data are withheld here. No public theorem in this guide relies on those later chains.

## Other routes to the facet problem

| Setting or profile on one side | Opposite side | Manuscripts |
|---|---|---|
| Three settings with (2,2,b), finite b, or (2,3,3) | Any finite settings and answers | Bell-Two-Bits and Bell-Three-Inputs in extensions |
| Three settings with (2,3,4) or (3,3,3) | Any finite settings and answers | Bell-Prism and Bell-Cube in continuations/profiles, with Bell-Pairs, Bell-Triad and Bell-Support |
| At most five binary settings | Arbitrarily many finite binary settings | Bell-Five-Inputs in extensions |
| Three settings including the profiles (2,3,5), (3,3,3) and (2,4,4) | Arbitrarily many finite binary settings | Bell-Widths, Bell-Frontier and Bell-FourFour in continuations/profiles |

The profile arguments aim for real maximally entangled qubit witnesses. In the last row a sufficient criterion is q − m ≤ 22, with q the number of distinct tight words on the three-setting side and m the dimension of its product of response simplices, after the reductions in the papers. A further corollary covers fewer than 36 possible words on that side. The binary assumption on the opposite party matters for this corollary.

## Other Bell questions

* **Foundations** includes Bell-Threshold and the longer Bell-VPB on the detection-efficiency window for a Schmidt-number threshold, Bell-Trials on sample plans, Bell-Concurrence on the pure two-qubit I3322 curve, Bell-Dimension on dimension and required outcomes for a family of nonfacets, and Bell-Game on a particular identity game.
* **Extensions** includes Bell-Sharp on dimension witnesses and robust self-testing at the optimum, and Bell-Qutrit on a four-binary-setting example. Trial plans and synthetic checks are theoretical work.
* **Continuations/dimension** follows the construction of binary scores from powers of two in Bell-Linear through all ranks in Bell-Interval and Bell-Universal. For their own normalized scores S in [0,1] these papers claim the sharp squared extraction fidelity S + (1 − S)/R for a maximally entangled target of rank R. Bell-Universal claims O(1 + log log R) inputs per party and O(R) total absolute probability coefficients, with large constants. The replay checks individual instances, including 58 ranks for Bell-Universal. The general rank claims require the analytic arguments.

The separate CHSH project fixes the Bell score and studies the threshold for extracting a singlet. Its no-communication and one-bit variants have different resources. The articles on other Bell scores supply no direct solution of that threshold.

## What was retained

The collections include the selected manuscripts, sources, finite checks and inputs needed for the documented replay paths. They omit duplicate revisions, raw exploratory runs, abandoned filters, operational archives and unverified later width-two chains. The separate orthogonality study of 21 rays concerned the maximum number of complete triples in dimension three. It did not enter any Bell proof and is outside this release. A successful replay verifies the implemented finite tests under the stated mathematical reductions. It supplies neither a proof-assistant certificate of the prose nor an external referee report.
