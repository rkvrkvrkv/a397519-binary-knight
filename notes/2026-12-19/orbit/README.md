# Fractional covers of a channel code and the cost of broken symmetry

**Kirill Romashov research project · 19 December 2026 · Lean 4.19.0**

[Original one-page note](https://github.com/rkvrkvrkv/a397519-binary-knight/blob/main/orbits/2026-12-17/overlap/Orbit-Overlap.pdf) · [Lean proof](Overlap.lean) · [Examples and sharpness](Examples.lean)

Suppose a receiver must guess one uniformly chosen word from a finite code. We know the decoding performance on several overlapping subcodes. When can we use their **average** success probabilities to bound that of the whole code?

We verify the finite fractional-cover and size-cutoff bounds from the note. We also give a correction for arbitrary subcodes. The correction has a sharp common coefficient, as witnessed by a four-word deterministic channel. The claims concern finite probability tables with rational entries. No priority claim or external referee check is implied.

## Statement

Let $U$ contain distinct input words. Let $O_i$ be subcodes, with nonnegative weights $w_i$ satisfying $\sum_{i:x\in O_i} w_i\ge 1$ for each $x\in U$. Any overlaps are allowed. Write $P_c(L)$ for optimal one-guess success with a uniform input on $L$, and $\rho_L(x)$ for conditional success under maximum-likelihood decoding with uniform tie breaking. Take $0\le s\le1$.

Define the two tail areas and their minimum

$$
 A_s(L)=\sum_{x\in L}(\rho_L(x)-s)_+,
 \quad B_s(L)=\sum_{x\in L}(s-\rho_L(x))_+,
 \quad J_s(L)=\min\{A_s(L),B_s(L)\}.
$$

Then the following holds for arbitrary subcodes.

$$
 |U|(P_c(U)-s)_+ + J_s(U)
 \le \sum_i w_i\big[|O_i|(P_c(O_i)-s)_+ + J_s(O_i)\big].
$$

**Proof.** Removing competing words preserves a winning word and can only reduce the number of ties. Thus $\rho_U(x)\le\rho_{O_i}(x)$ for every covering subcode containing $x$. Applying the positive part after subtracting $s$ and summing the weighted comparisons gives $A_s(U)\le\sum_i w_i A_s(O_i)$. Finally $A_s(L)-B_s(L)=|L|(P_c(L)-s)$, so $A_s(L)=|L|(P_c(L)-s)_++J_s(L)$. The proof counts each distinct input once on the left.

For a transitive subcode with channel-preserving permutations of inputs and outputs, $\rho_{O_i}(x)$ is constant. Thus every $J_s(O_i)$ vanishes. Dropping $J_s(U)\ge 0$ proves equation (1) in the note. Different subcodes may use different symmetries.

If $P_c(O_i)\le s$ for every part of size at least $L$, we get the sharper finite cutoff

$$
 P_c(U) \le s + \frac{1-s}{|U|}\sum_{i:|O_i|<L} w_i |O_i|
 \le s + \frac{L}{|U|}\sum_i w_i .
$$

## Why the gap term matters

Take four equally likely inputs $0,1,2,3$ with deterministic outputs $0,0,1,2$, respectively. Cover by $\{0,1,2\}$ and $\{0,1,3\}$ with unit weights. The two indistinguishable words occur in both parts. At threshold $s=2/3$ each part has zero excess over the threshold and the whole code succeeds with probability $3/4$.

| Code | Conditional success by word | $\lvert L\rvert(P_c(L)-s)_+$ | $J_s(L)$ |
| --- | --- | ---: | ---: |
| Whole | 1/2, 1/2, 1, 1 | 1/3 | 1/3 |
| First part | 1/2, 1/2, 1 | 0 | 1/3 |
| Second part | 1/2, 1/2, 1 | 0 | 1/3 |

Here the corrected inequality is an equality. Replacing the coefficient of $J_s$ **on both sides** by $\lambda$ would require $(1+\lambda)/3\le2\lambda/3$. Every rational $0\le\lambda<1$ fails, as proved by `Examples.coefficient_sharp`. This does not assert optimality for all other ways of measuring nonuniformity.

As a positive control, the three input words $001,010,100$ on the binary symmetric channel with crossover $1/10$ have success $0.84$. Each pair has success $0.90$. Lean verifies the three explicit transpositions, all row totals, the fractional cover with weights $1/2$, and the exact scores.

## Formal dictionary

| Lean name under `Overlap` | Mathematical role |
| --- | --- |
| `ml W ys L` | $\sum_y \max_{x\in L} W(x,y)$ for integer row mass $B$. Divide by $B\lvert L\rvert$ |
| `scale U.length` | $M=\lvert U\rvert!$, divisible by every positive tie count |
| `rho W ys M L x` | $MB\rho_L(x)$ |
| `Part.weight`, `Covers` | Integer weight numerators, with denominator $D$ |
| `Symmetric` | Input/output reindexings preserving the channel score and transitive on the part |
| `share_restrict`, `rho_total`, `rho_constant` | Restriction, exact ML normalization and symmetry arguments |
| `gap_identity`, `corrected_cover` | Tail-area identity and arbitrary-subcode bound |
| `fractional_cover`, `cutoff_sharp`, `cutoff` | Finite (1), refined cutoff and finite (2) |

For a probability interpretation, take $D,B>0$, a nonempty distinct input list and a list enumerating the outputs without repetitions. The threshold passed to Lean is the numerator $Bs$, chosen integral by scaling all row scores if needed. The algebraic inequalities make sense for more general nonnegative tables. The sublist hypothesis fixes the order of each part to be inherited from the whole code. Each finite subset admits this order. The formal theorem assumes the listed permutations explicitly. A general derivation of those witnesses for arbitrary coordinate groups, passage to real probabilities and Mergen's asymptotic channel theorem lie outside these files.

## Reproduce

With Lean 4.19.0 and Python 3 installed, run `sh check.sh` from this folder. It compiles from source in an empty temporary directory, examines the printed axiom dependencies of 14 declarations and tests that Lean rejects a false score. No Mathlib checkout is required.

Kirill Romashov initiated and directed the project. OpenAI's ChatGPT developed the arguments, Lean code, examples and exposition. The finite inequalities verify their written formal statements. Independent review of the definitions and mathematical correspondence is welcome.
