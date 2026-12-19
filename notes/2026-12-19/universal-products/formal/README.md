# Lean 4.19.0 · Two-digit products

[Main theorem](UMain.lean) · [Count definition](UCount.lean) · [Rational cuts](URateCuts.lean) · [Dependency audit](Audit.lean) · [Recorded check](check.log) · [Article](../Digit-Products-IV.pdf)

Run the command below with Lean 4.19.0 and Python 3 on PATH. The toolchain is pinned in this folder. No Mathlib or network connection is needed after installation.

~~~sh
python3 check.py
~~~

The checker copies the proof sources to an empty temporary directory and rebuilds them there, using only Init and previous modules. It checks dependency reports against an allowlist of propext, Classical.choice and Quot.sound, rejects warnings and panic diagnostics, tests that a false equality fails and replays the declarations over a fresh Init environment. Replay uses Lean's own kernel. The replay driver imports compiler utilities. The negative control and the examples in Audit.lean are separate checks.

## Reading the statements

All public names below are in DP.Gen. The factors have exactly k digits. They are positive, leading zeros are excluded and the table includes squares. The collision list enumerates unordered pairs of different representations by orienting their larger factors. The proofs work with the resulting list lengths.

| File | Main declarations and roles |
|---|---|
| [UBase](UBase.lean), [UPairs](UPairs.lean), [ULoss](ULoss.lean), [UCount](UCount.lean) | Allowed, Collision, words, pairs, loss, ambiguous, collisionCount. Membership, completeness and absence of duplicate rows. |
| [UTrim](UTrim.lean), [UUnits](UUnits.lean), [UOffset](UOffset.lean) | Trimming and recovering zero-ending words, coprimality of reduced ratios and the common offset for nonunit digit gaps. |
| [UJoint](UJoint.lean), [UPrefix](UPrefix.lean), [UTail](UTail.lean), [USum](USum.lean) | The three-way branch, resolution of the numerator, delayed choices and geometric summation. |
| [UBound](UBound.lean) | collision_finite states the squared integer inequality with constant 144 and the actual maximum divisor count. |
| [UMain](UMain.lean) | collision_rate_uniform, collision_rate, loss_rate, little_o, almost_all. The uniform threshold may depend on the base, rational comparison and multiplier. |
| [UEquiv](UEquiv.lean), [URateCuts](URateCuts.lean) | same_rates and growth_cuts transfer both root limits between all three sequences for every base at least two. |
| [UBinary](UBinary.lean) | Binary.rate and Binary.positive_fraction prove the exceptional behavior at base two. |
| [URatioPairs](URatioPairs.lean), [U61Pairs](U61Pairs.lean) | RatioPairs.eq_slice and Rate.ratioCollisions_eq give the exact binomial coefficient for the supported count. |
| [U61Graph](U61Graph.lean), [UUpper61](UUpper61.lean), [U61SliceRate](U61SliceRate.lean) | Rate.ratioCount_eq, Rate.ratio_bracket, Rate.slice_bracket, Rate.slice_lower and Rate.slice_numerical. Integer witnesses at every mesh precision. |
| [UBridge](UBridge.lean) | Rate.lower_all_three, Rate.numerical_all_three and Rate.beyond_nine_fourths for the full count and loss. |
| [UZeroRate](UZeroRate.lean), [UFixedRate](UFixedRate.lean), [UVarying](UVarying.lean) | ZeroRate.golden_lower for the full sequence. Fixed.sharp and Fixed.varying_sharp for restricted counts with a cost condition. |

The RootUpper and RootLower predicates use all strict rational comparison bases and all integer multipliers. The polynomial signs and arbitrarily fine brackets are formalized. Interpreting them as real-number limits needs no numerical approximation. The stronger upper estimates in the written appendices, the infinite family of dilations and finite comparison up to numerator 4096 lie outside this formalization.
