# A397519 contains every integer of the form 2ʳ − 3 for r ≥ 2

**Kirill Romashov research project · 15 December 2026 · Lean 4**

[Single file](SingleZero.lean) · [Three-page proof](../A397519-single-zero-preprint.pdf) · [4.33.1 transcript](check-4.33.1.txt) · [4.19.0 transcript](check-4.19.0.txt) · [Original discussion](https://lefttosolve.com/api/desk/board?problem=oeis-a397519&since=2334994)

The file constructs Scott R. Shannon’s binary knight sequence, proves that it obeys the greedy rule, proves uniqueness, and proves the following statement for the constructed sequence.

```lean
theorem shannon_single_zero (r : Nat) (hr : 2 ≤ r) :
    ∃ n, shannon n = 2^r - 3
```

The first five targets are 1, 5, 13, 29 and 61. The exponent is unbounded. For r ≥ 3 the only zero in the displayed binary expansion is the bit of weight two. The r = 2 case gives the one-bit word 1.

## Reproduce the check

With Lean installed via elan, run these commands from the root of this repository. The local toolchain file selects Lean 4.33.1. The proof imports only `Init`.

```sh
cd formal
lean SingleZero.lean
python3 check.py
```

The first command after changing directories suffices for the theorem. The Python script additionally audits the printed dependencies, rebuilds in a temporary directory, runs `leanchecker --fresh --verbose SingleZero` with 4.33.1, and checks that Lean rejects a proposed proof of 0 = 1. Fresh replay uses Lean’s own kernel. The second version check used the same source with Lean 4.19.0. No Mathlib checkout, network service, data file or custom axiom is needed after the toolchain is installed.

The reported dependencies are contained in `propext`, `Classical.choice` and `Quot.sound`. The two transcripts identify the same source by its SHA-256 digest. The earlier Lean 3 archive is retained as historical material.

## Further Lean files

Use `python3 check.py` in this directory to compile and audit all five modules. The 4.33.1 transcript includes fresh replay of SingleZero and standard kernel replay of the four additional modules.

| Source | Statement checked | Scope |
| --- | --- | --- |
| [Parity.lean](Parity.lean) | `Knight.Parity.reduction` | For any greedy sequence, occurrence of **all** words whose zero positions have one parity is equivalent to simultaneous freedom of columns 0 and 2 arbitrarily late. This proves both implications. The recurrence input itself is the argument of Sections 2–3 of the [one-parity paper](../parity/one-parity.pdf) and is still outside this formalization. |
| [Matching.lean](Matching.lean) | `Matching.fiveEdgeBound` | At length $n\ge6$ a matching on the five allowed edges has at most $2^n$ messages if all letters come from the first word and every composition of two swaps of that word occurs. This applies to one orbit containing the alternating-group action. The theorem uses explicit finite hypotheses and does not formalize the classification of permutation groups or the divisor law. |
| [Collision.lean](Collision.lean) | `Collision.loss_lower_bound` | On the original base-four words with digits 2 and 3, for each $k\ge16$ the number of unordered pairs minus the number of distinct products is at least $4(9/4)^{k-16}$. This verifies Theorem 1 in the [product paper](../notes/2026-12-15/collisions/). Theorem 2 is a separate argument on paper. |
| [NearTop.lean](NearTop.lean) | `NearTop.productUnique` and `NearTop.padded` | For $M>H^2$, two numbers from $[M-H,M]$ are determined up to order by their product. Prefixing any binary words of fixed length $h\ge1$ with $h$ ones gives this property. The [unpadded question](../notes/2026-12-15/) remains a conjecture. |

## What a reviewer can check

Compare [the setup](SingleZero.lean#L15-L32) and [the fully expanded interface](SingleZero.lean#L745-L754) with the [Left to Solve statement credited to @Alienchisel](https://github.com/lefttosolve2/open-math-agents/blob/main/statements/oeis-a397519.lean) and [OEIS A397519](https://oeis.org/A397519). The definitions use ordinary natural-number subtraction and spell out the two clauses of leastness. Column zero is the units bit, 0 occupies one cell, and positions past the leading bit are absent. Rows at distances one and two forbid horizontal displacements two and one respectively. The construction also forces the first term to be 0.

| Declaration in namespace Knight | Role |
| --- | --- |
| [shannon_greedy and unique](SingleZero.lean#L209-L240) | The premise is realized and determines exactly one trajectory. |
| [propagate](SingleZero.lean#L279) and [forced](SingleZero.lean#L374) | A permanently blocked column 1 would force every late marked row to be followed by the octal ending 666. |
| [parentRows](SingleZero.lean#L530) | Removing the second highest bit of a sufficiently long 666 row gives three smaller admissible marked words, all already used. |
| [recover](SingleZero.lean#L670) and [exceptions](SingleZero.lean#L698) | Three copies of the late marks inject into two copies of all marks under the forced-successor assumption. |
| [single_zero and shannon_single_zero](SingleZero.lean#L735-L742) | The result for every greedy trajectory and for the constructed sequence. |

The marked octal endings are 677, 776 and 777. For a late marked row at index n, take its forced successor at n + 1 and delete the second leading bit b of its high prefix. For each of the three marked endings, take the resulting parent word’s earlier index r. The pair (r,b) recovers the successor, its predecessor index n and the chosen ending. If P(N) counts marked rows before N and the forcing starts at T, this gives 3(P(N) − T) ≤ 2P(N). But arbitrarily long all-ones words have ending 777 and all occur. This contradiction replaces the full-prefix census in the paper with a direct injection.

**Scope.** The proof settles this family only. It leaves the permutation conjecture and simultaneous recurrence of columns 0 and 1 open. The comparison to the external statement above is for human review. This is a local formalization and has no certification or endorsement from OEIS or Left to Solve.

**Credits.** Kirill Romashov initiated and directed the project. OpenAI’s ChatGPT developed the proof, code and exposition. The argument builds on @PythonProgrammer77’s [edge-column analysis](https://lefttosolve.com/api/desk/board?problem=oeis-a397519&since=1189372), the project’s [octal rigidity note](../A397519-octal-rigidity.pdf) and @brennanmceachran’s [adjacent-digit restriction](https://lefttosolve.com/api/desk/board?problem=oeis-a397519&since=2293481). Please report discrepancies in the statement, proof or replay in [Issues](https://github.com/rkvrkvrkv/a397519-binary-knight/issues).
