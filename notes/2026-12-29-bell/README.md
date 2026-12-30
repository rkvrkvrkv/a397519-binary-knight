# Bell inequalities and single-copy CHSH extraction

The [30 December CHSH revision](chsh/2026-12-30/) gives the open interval (2.07263217770165, 2.07266119708916) for the unrestricted threshold and a right slope bound of 1/131. Separate papers cover two qutrits without communication and a qutrit receiver with a forward bit. The endpoint identification in Part VII is provisional.

## Release of 29 December 2026

Kirill Romashov · 29 December 2026 · Working papers for independent verification

[По-русски](README-RU.md) · [Verification record](VERIFICATION.md) · [Guide for research agents](AGENTS.md) · [File index](index.json) · [Cite these papers](papers.bib)

## What is the smallest CHSH score that guarantees singlet extraction?

We study the best overlap with a maximally entangled two-qubit projector on one copy, then take the worst realization consistent with the CHSH score. The baseline 1/2 is always attainable by discarding the input and preparing a product. In the table, all communication restrictions refer to extraction. No messages are exchanged during the Bell test.

| Allowed resource | Proposed result | Where to test it |
|---|---|---|
| Deterministic local channels without communication | $2.07261682935828 < \beta_* < 2.07266125466431$. The proposed upper and lower bounds on the entire overlap curve differ by less than 0.00002938920. | [38-page paper with Appendix L](chsh/CHSH-Threshold-v9.1.pdf), [guide and certificates](chsh/README.md) |
| One forward message from an alphabet of M ≥ 2 symbols | At score 2+δ the unrestricted-dimension gain has order δ min(1,M√δ). In particular one bit suffices for every δ > 0. For a sender of dimension at most d ≥ 2 the proposed least alphabet for the full straight line is ceil(d/2). | [9-page paper](chsh/CHSH-One-Way-v3.pdf), [source](chsh/one-way/CHSH-One-Way-v3.tex) |

At 2.01 a product of local maps alone can still be limited to 1/2. With one forward bit the proposed universal lower bound is above 0.50075813706. At 2.08 even without communication the proposed worst-case overlap is between 0.50485517 and 0.50488428.

The exact no-communication threshold and the full optimal curve remain open. The [literature comparison](chsh/literature.md) explains the reference formulas. [N8 contribution #232](https://github.com/jpbruneton/open_quantum_problems/issues/232) is a submission for review.

## Which Bell facets admit a quantum violation?

This is [IQOQI problem 26.B](https://oqp.iqoqi.oeaw.ac.at/bell-inequalities-holding-for-all-quantum-states) for two parties, including marginal terms. We seek a strict violation of every nontrivial local facet. This differs from computing its quantum maximum. The general question and the unrestricted 3 × 4 scenario remain open here.

* [One measurement with at most five outcomes](bell/continuations/four-by-three/Bell-Five-Row.pdf). Alice has four settings and Bob three. One of Alice's settings suffices for this restriction. The other six finite alphabets are arbitrary. [Six representatives](bell/continuations/four-by-three/Bell-Six.pdf) gives a necessary condition on a possible obstruction.
* [Two binary settings and a third of any finite size](bell/extensions/TwoBits/Bell-Two-Bits.pdf), [profile (2,3,3)](bell/extensions/Three/Bell-Three-Inputs.pdf), [profile (2,3,4)](bell/continuations/profiles/Bell-Prism.pdf) and [profile (3,3,3)](bell/continuations/profiles/Bell-Cube.pdf) put restrictions on one party.
* [At most five settings at one site](bell/extensions/Five/Bell-Five-Inputs.pdf) assumes **binary outcomes on both sides**. It uses integer certificates.
* [Full chronology and limits](bell/chronology.md) separates the 142 masks for a column with five live labels from the later five-representative theorem and from the width-two branch.

## How much entanglement does the first violation certify?

* [Schmidt-number threshold](bell/foundations/papers/Bell-Threshold.pdf) and [extended analysis](bell/foundations/papers/Bell-VPB.pdf). The proposed exact window for the specified tilted family is $1/N<\eta\le3/(3N-2)$ for $N\ge3$. At N=3 the upper endpoint is 3/7. [Trial counts](bell/foundations/papers/Bell-Trials.pdf) concern the stated statistical test.
* [Sharp witnesses](bell/extensions/First/Bell-Sharp.pdf), [a qutrit test](bell/extensions/Qutrit/Bell-Qutrit.pdf) and [the general construction](bell/continuations/dimension/Bell-Universal.pdf) study different functionals. Their extraction curves do not apply to ordinary CHSH. The qutrit data are synthetic.

For the other papers and exact assumptions use the three collection guides for [foundations](bell/foundations/README.md), [extensions](bell/extensions/README.md) and [continuations](bell/continuations/README.md).

## Attribution and review

Kirill Romashov initiated and directed the project. OpenAI ChatGPT contributed substantially to the mathematical ideas, derivations, computations, proof checks, literature search and writing. Internal replication involved multiple AI-assisted analyses. There is no claim of external peer review, proof-assistant certification or established priority. Please cite the relevant title, edition and commit when comparing or extending these results. Report the first failing lemma, test case or check in [Issues](https://github.com/rkvrkvrkv/a397519-binary-knight/issues). No new blanket license is granted in this release.
