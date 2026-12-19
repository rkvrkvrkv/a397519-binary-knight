# A simultaneous switch in the balls problem

Kirill Romashov research project · 19 December 2026  
Kirill initiated and directed the project. OpenAI's ChatGPT produced this formalization, proof and code. External review and priority are open.

**Result.** For any finite list of two-label assignments, if every owner has a discrepancy of at most one between these two labels, one fixed pairing of surplus owners with deficit owners allows every subset of its pairs to switch simultaneously. Lean 4 checks this statement for arbitrarily many owners and colours. A separate computation demonstrates why one cannot certify a proposed pairing by testing only its individual switches.

## How to verify

Run `sh replay.sh` with Lean 4.19.0 and Python 3.10+ on PATH. Only the standard libraries are used. See [the recorded output](replay.log). The printed axiom list is the standard trio of propositions, choice and quotients. The Python program uses explicit checks even under optimization. If desired, verify local files with `sha256sum -c SHA256SUMS`.

## What Lean proves

In [Switch.lean](Switch.lean) each position of a list is one original colour. Its arc is the ordered pair of owners of the two balls with the selected auxiliary labels. Parallel arcs and loops have distinct positions. The relation `Flip` permits retaining or reversing each arc, without moving a position. In the assignment, reversal exchanges the two labels at that colour and keeps all other labels unchanged.

The theorem `Petrov.simultaneous_switch` takes any such list and a unit-imbalance hypothesis. It produces a list of matched endpoints with each surplus occurring exactly once as a tail, each deficit exactly once as a head, and no duplicates on either side. **One matching is fixed before the choice of subset.** For every Boolean selector on its pairs there exists a flip that exchanges the two counts at exactly the selected endpoints and preserves both counts everywhere else. This covers either sign of the exception matrix because the selector may use either end of a pair.

The proof contracts two arcs through an internal vertex, or removes a loop. A reversal of a contracted arc lifts to two reversals, so both incidences at the internal vertex are unchanged. When no vertex is both a head and a tail, the remaining arcs have the required endpoints. Permutations used to expose the contracted arcs are undone in the proof.

This verifies the abstract two-label lemma of [§2](https://github.com/rkvrkvrkv/a397519-binary-knight/blob/main/transfer/Petrov-Swaps.tex). The translation from the balls to the arc list is described above. The initial balanced labelling, ball-level reduction, matrix classification, strategy certificates and the full conjecture are outside the Lean theorem.

## A cut criterion for a proposed matching

Here is a separate elementary argument, checked on finite instances by [check_switch.py](check_switch.py). It is not part of the Lean proof.

Let G be the directed multigraph of original arcs, X the surplus vertices and Y the deficits. A proposed bijection from X to Y defines an arc set M. For any vertex subset S let out(H,S) count arcs of H leaving S, with multiplicity. Then

> Every subset of M can be switched simultaneously if and only if out(M,S) ≤ out(G,S) for every S.

For necessity select precisely the matching arcs leaving S. Reversing original arcs R subtracts their divergence from the original tail counts. To realize the selected moves the net number of reversed arcs out of S must be out(M,S), so the cut must have that much capacity.

For sufficiency fix any selected subset of M. Add a source with one arc to each selected tail and a sink with one incoming arc from each selected head. All arcs have unit capacity. If r pairs were selected, the cut containing the source and S but excluding the sink has capacity

    out(G,S) + r − (# selected tails in S) + (# selected heads in S).

The subtracted difference is at most out(M,S), so every such cut has capacity at least r. Start with zero flow and augment along residual source-to-sink paths by one unit. If the sink becomes unreachable, the vertices reachable from the source have all outgoing arcs saturated and no positive incoming flow, so the flow value equals their cut capacity. Thus all r source arcs are filled. Reverse the original arcs carrying one unit. Their divergence is exactly the required difference of endpoint counts.

Maximizing out(M,S) over bijections gives an immediate stronger test. **Every bijection works for all its subsets** exactly when every cut has capacity at least the minimum of the number of surplus vertices inside and deficit vertices outside. Pair that many vertices across the cut, then match the leftovers arbitrarily. This stronger property can fail, as the following instance shows.

## Ten owners, fifteen colours, a failed shortcut

Number owners 0 through 9. Use the five initial arcs

    (0,7) (1,8) (2,5) (3,6) (4,9)

and the ten arcs of the cycle through 0,1,7,8,2,3,4,5,6,9 and back to 0. Owners 0 through 4 are surplus. Owners 5 through 9 are deficit. To realize the other eight auxiliary labels j = 2,…,9, list each owner x exactly 1 + ((x+j) mod 2) times in column j, assigning the fifteen positions in each column to the fifteen colours. Each owner has fifteen balls and each label occurs once per colour. All row and column margins of the exception matrix are five.

The cycle gives a directed path for every individual surplus-to-deficit choice. Every one of the 120 bijections passes all singleton tests. Yet for S = {0,1,7,8} there is only one outgoing arc. The pairing i ↦ i+5 cannot realize both 0 ↦ 5 and 1 ↦ 6 at once. In fact 3 × 2 × 3! = 36 pairings send both 0 and 1 outside S and fail. Direct enumeration verifies **exactly 84 of 120** work for every subset. The five initial arcs themselves are one valid pairing.

This is a counterexample to a shortcut in checking a proposed pairing. It agrees with the switch lemma. The paper's separate certificate rule requires an acceptable subexchange for each possible pairing, with the subexchange allowed to depend on that pairing.

## Finite checks

- All 24,310 arc multisets on three named vertices of lengths zero to eight and all 245,157 on four named vertices of lengths zero to seven. Of these, 57,893 have unit imbalances. Loops and repeated arcs are included. Ordering does not affect reachable count changes.
- For each eligible multiset, all bijections and all their subsets. An independent subset-sum calculation agrees with the cut test. Vectors are encoded in base 2k+1, with k arcs, so two distinct vectors in the coordinate range from −k to k cannot collide.
- In the ten-owner example all 32,768 labelled reversal masks were additionally evaluated as explicit integer vectors. The program checked 120 × 32 combinations of pairing and subset.
- The [published physical example](example.json) was replayed directly as an involution. Its 64 swaps use distinct slots, its 22 remaining slots are fixed, and each owner ends with one ball of every colour. This is a different example from the bottleneck construction.

## Input provenance

Git blob IDs in [the source repository](https://github.com/rkvrkvrkv/a397519-binary-knight/tree/main/transfer). Only the unchanged example JSON is needed for replay. The code here does not call either upstream implementation.

| Source | Git blob ID |
|---|---|
| Petrov-Swaps.tex | 15b4c4ad55194c6c325c86ed84f6164b4eab2461 |
| src/example.json | 4cd15895313f320b21d5f513e35162e3eb12d10c |
| src/swaps.cpp | 10158e8e541746ba417fd4f3eefd1fc657033831 |
| src/petrov.cpp | 450e72e5cb98eaefbf0395b881a76331344f8a36 |
| src/test_swaps.py | f9f43182502ec23ea2943e17fc33585e0cf80813 |
