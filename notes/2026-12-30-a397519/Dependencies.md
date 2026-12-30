# Dependencies and changes since 26 December

## Prior results

The [earlier one-parity theorem](../../parity/) and [power bounds for prescribed pairs](../../power-bounds/) precede this work. The [26 December papers](../2026-12-26/greedy/) gave a proposed gain by a positive power of the iterated logarithm along a sequence. Their variational rate for arbitrary lists measures a different object. For the density and powers-of-two criteria see [the dated external antecedents](References.md).

The letter H in Technical denotes the earlier research tree. Consult the [December proof sources](../2026-12-26/Proofs-and-checks.zip) by document stem, especially Profile, Rate, Third, Visible, WrongPoint, FrequentLevels, LevelsTime, Islands, FairEdge, affinity and ThreePower. For later paths use [R2](R2/). Some earlier proofs are in Russian.

## Changes and logical roles

| Original number | Input and contribution | Status |
|---|---|---|
| R2 | [Half](R2/work/counting/Half.md), [Restart](R2/work/counting/Restart.md) and [Activation](R2/round2/audit/Activation.md) refine Third and Profile | Working proofs. Proposed square root of the iterated logarithm as gain |
| 1 | Earlier edit, activation and new simultaneous transport | Proposed iterated-logarithm gain |
| 2, 4, 5, 5a, 11–14 | Separate class-size work | Outside this release. No proof of 20 depends on the class-size estimates |
| 3, 16 | Local legality, disjoint groups, controlled exceptions | Relaxations. Only the blocked-site versions are included |
| 6, 7 | Minimality, projection and a finite tree of omitted masks | First release and eventual count. Powers of two are an earlier special case |
| 8–10 | [Saturation](R2/work/counting/Saturation.md), [Blocks](R2/round2/audit/Blocks.md) and [Drift](R2/round2/rank/Drift.md) | Mixed masks. Earlier overlap for the fixed-orientation estimates |
| 15, 17–19 | Relative tests, activation, marked gaps, inverse counts | Intermediate working bounds through a single logarithm |
| 20 | Uses specific lemmas from 1, 15 and 17–19, plus ThreePower and history estimates | Proposed block gain. Numerical exponent unavailable |
| 21, 22 | Recurrence of every alternating chain, then one or two outputs | Conditional bounds. Automata alone give no recurrence |
| 23 | A two-step gap estimate for recurrent masks | Does not establish the missing recurrence |
| 24, 25 | Local ideals, matching rational certificates, extra interior constraints | Bounds on average length. Optimality of 24 is for its specified program |
| 26 | Counters, affinity and [Desync](R2/round2/recurrence/Desync.md) | History cost in a specified phase regime |
| 27, 28 | Injectivity at fixed offsets, compatibility, static projections | Necessary lengths. The sharp single-neighbour constant concerns one projection |

## Audit changes

* Count the incomplete last layer to get the exact one-parity lower limit. Deduce logarithmic density separately from (65).
* Retain exterior representatives only if their balls meet the block. Augment the one-colour list by compatible starts before thinning. In the compact paper, a finite median argument gives a selection at sublinear cost.
* For (76) use physical distance four and independent sets on paths modulo four. Shorten the actual intermediate row and pay for both inverse maps.
* The release keeps formula numbers. The main technical paper omits the numerical table and the separate class-size results. In the public version of 27 the extra assumption is stated directly in terms of a cofinite recurrent mask.
* Verify first the applicability of the history estimates to past shifts down to −2 and the uniform inverse accounting for every attempted edit. The proof of (65) is open to review. Its deduction of (66) and the integral bound require no additional conjectures.

