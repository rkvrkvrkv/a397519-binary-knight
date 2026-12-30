# CHSH extraction on one copy

The [30 December CHSH revision](2026-12-30/) gives the open interval (2.07263217770165, 2.07266119708916) for the unrestricted threshold and a right slope bound of 1/131. Separate papers cover two qutrits without communication and a qutrit receiver with a forward bit. The endpoint identification in Part VII is provisional.

## Release of 29 December 2026

Kirill Romashov · 29 December 2026 · Open working papers for independent review

**No communication.** [The 38-page paper](CHSH-Threshold-v9.1.pdf) contains the enclosure, the whole-curve consequence on p. 2, the reduction on p. 3, and the complete English lower proof in Appendix L. The unknown quantity is the highest score at which optimal local extraction can still be as bad as preparing a product. In the notation below the working result is

$$
L=2.07261682935828 < \beta_* < 2.07266125466431=U.
$$

Put $t=2\sqrt 2$. For the worst guaranteed overlap $F(v)$ among realizations of score at least $v$, let $P_r(v)=1/2+\max(0,v-r)/(2(t-r))$. The proposed bounds imply $P_U\le F\le P_L$ on $[2,t]$. The largest vertical width is below 0.00002938920. This does not assume the actual curve is piecewise linear. The exact threshold and the full optimal curve remain open. See [the literature comparison](literature.md) and [N8](https://openquantumproblems.com/p/N8).

**One forward message.** [The 9-page paper](CHSH-One-Way-v3.pdf) and [its source](one-way/CHSH-One-Way-v3.tex) give an analytic argument. With M ≥ 2 possible messages and unrestricted sender dimension, the proposed guaranteed gain above 1/2 at score 2+δ has order δ min(1,M√δ). For one bit this yields threshold 2 and gain of order δ^(3/2) near 2. At 2.01 the explicit weighted bound exceeds 0.50075813706. With sender dimension capped at d ≥ 2, the proposed least alphabet for the full unlimited-communication straight line at all scores is ceil(d/2). See §4 for the order of the limits. The earlier unweighted estimate is in [Window](one-way/Window.md).

Both questions use a premeasurement input, binary observables, local bound 2, and squared fidelity with a two-qubit maximally entangled target. Operations can depend on the realization. All outcomes count. No communication occurs during the Bell test. The bit in the second paper travels from Alice to Bob only during extraction. This is a guarantee of existence, not a decoder given just a score.

## Reproduce the central claims

Run these commands **from this directory** using 64-bit Linux, Python 3.11 or later with NumPy and SymPy, g++ with C++17 and GMP development headers. Leave Python assertions enabled. Use a disposable checkout. Everything needed after installation is local.

~~~sh
python3 -B curve.py
python3 -B density_check.py v9/lower
python3 -B review_upper.py v9/upper
python3 -B v9/recheck.py --hashes --inherited
~~~

The last command checks the local SHA256SUMS list, then replays the operator, interval and inherited geometric certificates from a temporary copy. Its expected final line is “All selected checks passed”. Without --inherited, --portable substitutes the slower Python implementation of the operator test and omits the inherited C++ tests. For the main PDF run bash v9/build.sh with XeLaTeX. The one-way source is a standalone XeLaTeX file. File hashes refer to the distributed bytes, before rebuilding.

| Question | What to inspect | What replay can establish |
|---|---|---|
| Can an input prevent extraction? | §1, [English L](v9/lower/proof-en.md), [русский текст](v9/lower/proof.md), [witness](v9/lower/witness.json) | 61-component score and scalar certificate with 831 intervals and 22,988 nodes. Bounding arbitrary local channels also needs the analytic reduction. |
| Can an input inside the gap fool a restricted test? | §1.2 and [proposal](v9/lower/proposal.json) | Rotations achieve 0.500011185497… at 2.0726436579747… . This input fails as a new lower witness. |
| Does one law work for the continuum? | §2, [coefficients](v9/upper/final.json), [proof code](v9/upper/check.py) | 800 univariate conditions and 650 sectors on 6,878 leaves. The separate physical channel test samples a point per sector. The polynomial proof covers each entire patch. |
| Do optimal inputs require interior entangled pairs? | §4, [operators](v9/third/repaired.txt) | Certificate for the exceptional set in Theorem 7. Its mass bound 0.00003288 is a probability, not a measure of entanglement. |
| Why does a bit help? | One-way §§2–4 | Two decimal checks in review_upper.py. The instrument converse and matching argument are written proofs. |

## How the results depend on one another

The main enclosure needs no assumption of a finite optimal support, agreement of slopes or sign of a second variation. The stronger structural arguments also use [v6](CHSH-Threshold-v6.pdf) on duality, the [quaternion note](CHSH-Quaternion.pdf), [v7](CHSH-Variation-v7.pdf) on variations, [v8](CHSH-Curvature-v8.pdf) on transport and the [central](branch/measures/central-atom.md), [exterior](branch/measures/exterior-and-cuts.md) and [restricted](branch/convex/Off-Center.md) notes. These earlier numerical bounds are superseded. The history subdirectory supplies selected earlier derivations, not every exploratory computation mentioned in them.

A uniform gap for transported Bloch vectors does not prove strictly positive curvature. Both fixed constructions have slack. How much each contributes, whether the same labels with other weights could suffice and whether a single measure passes the reconstruction test of §10 remain open. In particular 0.92786695… is a flag contrast for a fixed-boundary problem, not the CHSH threshold.

The [lower review](lower-review.md) and [upper review](upper-review.md) are internal AI-assisted audits. Kirill Romashov initiated and directed the project. ChatGPT contributed substantially to the mathematics, proof search, computation, checking, literature comparison and writing. No external refereeing, proof-assistant verification or worldwide priority is claimed.
