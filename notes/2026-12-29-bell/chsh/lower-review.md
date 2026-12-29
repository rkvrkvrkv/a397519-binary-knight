# Audit of the two-row CHSH witness and selected structural arguments

29 December 2026. This is a second computational and mathematical reading by a ChatGPT agent in the same project. It includes a separately written density-matrix test. It carries no claim of external peer review, proof-assistant verification or priority.

## Findings

I found no counterexample to the lower construction or error invalidating its stated bound. With one input copy, deterministic product channels and overlap with a maximally entangled projector as the reward, the proposed witness gives a strict lower endpoint of $2.07261682935828$. The physical local dimension is $4+2+4\cdot 2=14$. The proof uses the extremal qubit-channel normal form. The analytic supplement and the numerical table must accompany the short account in Section 1.

The following claims have different evidentiary bases.

- A direct contraction, independent of the analytic upper estimate on extraction, verifies the input and score. For the actual lower witness the score is $2.07261682935828667562384430464955130994966140\ldots$.
- The upper estimate of $1/2$ on the *best* overlap for that witness needs the two-order inequality, the reserve and transfer arguments, and the exhaustive certificates. The matching lower estimate of $1/2$ uses pure product preparations.
- At $2.07264365797471161677\ldots$ a different input fails as a lower witness. Its test overlap is $0.50001118549703110378\ldots$. This invalidates sufficiency of the specified aligned scalar family. It gives no additional lower bound on the unrestricted threshold.
- The necessary interior-pair result uses its own operator test and convexity. It needs no finite support assumption. The central atom, transport, rank, uniqueness and strict nonoptimality statements involve further lemmas. They should be presented with their dependencies and symmetry hypotheses.
- Equality of the threshold and terminal slopes, strict positivity of the curvature test, the size of an extremal label set and the exact value of the unrestricted threshold remain open here.

## Independent contraction

The additional script "density_check.py" uses explicit Pauli matrices, Kronecker products, pure density matrices and conjugation by unitary matrices. It reads only the two parameter lists in the lower certificate. It never imports any of the project arithmetic code. With SymPy, from a directory containing the script and the project tree, run

    python3 density_check.py v9/lower

For each of 61 weighted terms it checks Hermiticity, unit trace and idempotence of the input. All weights are positive and sum to $1+b$ before normalization. The script constructs all four measurement products and computes the output overlap with the target projector. Both final quantities lie in $\mathbb Q(\sqrt 2)$, so their two-sided tests use rational comparisons and squaring with sign checks. Decimal displays are illustrative. The tested response on the actual witness gives $0.49995643366033934395\ldots$. That number concerns one particular response only.

## Analysis of the lower proof

1. Restricting local channels to the occupied blocks loses nothing by local pinching. The payoff is separately affine. A maximum admits an extremal realization, with pure outputs on flags. Opposite local labels cannot be used to select a channel.
2. With the appendix notation, the secondary-column choice $t=\max(\tau,|T|)$ satisfies $st\ge \sigma\tau$. The squared norm of the restriction to the primary and last plane is at most $s^2$. For $t>\tau$ subtract the smaller squared singular value, at least $(\sigma\tau)^2$, from the squared restricted Frobenius norm. This argument covers tilted channels.
3. For the joint row, subtracting the two negative pairings by polarization gives the four loss coefficients $1-R,1+R,1+R,1-R$ on $s^2,t^2,L_s,L_t$ in that order. One needs half the Frobenius squared norm on two-column arrays and the full vector norm on the mean last columns. In a mixed case the crude replacement of the joint loss costs at most $g(2+2R)$ in the large-order comparison.
4. The integral speed reserve applies at most once to the smaller contrast of a pair. The mode identity has a factor $1/2$ on the within-order bit variance. The zero-mode factor $4/3$ follows by subtracting $3(d-1/3)^2/4$ from $4/3$. Independent frame randomization contributes both last-axis variances. It is valid in the positive squared-error term.
5. The primary transfer uses an $x$-weighted penalty. Its first completed-square cost is proportional to $x$ rather than $x^2$. In the secondary transfer the three available penalties concern the central difference, flag difference and flag mean. The determinant test for the remaining quadratic form is positive.
6. For the signed trace estimate, if $C'<0$ the determinant reversal forces a loss of at least $2\sigma\tau$. In the final padding argument a negative coefficient on a column loss can simply be dropped, since the non-loss part of the corresponding budget is nonnegative. For a positive coefficient use $L_s\le2(s-|S|)$ or its secondary counterpart. The excess secondary cost is bounded by the stated $\omega(2-s^2-t^2)$.
7. The radical check bounds the coefficient functions below by affine functions before checking the two endpoints. It also checks the unsquared sign before the squared comparison. A homogeneous positive-coefficient check after subdivision covers the closed unit square, including the boundary.
8. Equality analysis for the original witness uses strict scalar comparisons to exclude the two large cases and their mixtures. The two small orders force zero contrast, then pure preparations at the centers and on each row. Connectedness and purity force the preparations to match. This argument depends on the fixed input and permits no conclusion that every input on the same labels has the same behavior.

## Replay record

All checks listed here passed in isolated copies. The three lower arithmetic programs share the same underlying analytic estimates. Their interval counts differ because their subdivisions differ.

| Component | Result |
| --- | --- |
| Earlier harmonic lower branch | 827 cells in the integer implementation, 973 in the directed-decimal cross-check with 66,276 two-dimensional calls |
| v9 unrestricted lower proof | 402 + 19 + 44 + 366 = 831 cells and 22,988 homogeneous nodes |
| Diagonal obstruction | 308 cells and a directly verified improving channel |
| Interior-pair test | 2,082 noncentral leaves, 67 collar leaves, separate central comparison |
| Rational interior cross-check | 320 interpolation-node tests and 128 sector comparisons |
| Inherited structural checks | 31 central, 38 arm, 9 two-role, 15 exterior, 25,422 restricted-class leaves |

The earlier lower witness and analytic note matched the copies under v9 byte for byte. The two earlier numerical implementations test the same data. The new density calculation does not prove the optimization over arbitrary channels.

## Conditions to keep explicit

- State the scalar family with $0\le x,s_i,t_i\le1$. The excluded shortcut concerns the specified common parameters, boundary data and allowed mixtures only.
- The interior mass $>0.00003288$ is a bound on the probability of a set of conditional blocks in the reduced model. Each such pair has CHSH score below two for the chosen observables. This does not classify the maximum CHSH score of each conditional state under new measurements.
- The rank theorem assumes conditional maximally mixed marginals and a mixture of at most two maximally entangled projectors per pair. Its rank conclusion holds almost everywhere at free labels. Central uniqueness is conditional on a fixed opposite maximizing list in the symmetry-averaged problem. Joint uniqueness does not follow.
- The final inequality of the transport section uses the spin-averaged input or spin-averaged payoff. A general unsymmetrized payoff contains extra one-body terms. The transport operator itself depends only on the two-body correlations.
- $x_*$ is a contrast in the fixed-boundary row problem. The identity transition and the example at $x=0.9$ concern row responses in that problem.
- The unrestricted structural consequences also use the v6 finite dual and measurable block reduction and the independent central-atom and exterior notes. Their arithmetic was replayed and the main deductions read against these assumptions. This audit does not replace a full external review of the entire chain or of the all-angle upper operator certificate.
