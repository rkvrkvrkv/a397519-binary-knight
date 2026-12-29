# What the CHSH threshold measures

This comparison uses one shared state, the usual CHSH normalization (local bound 2, quantum maximum $2\sqrt{2}$), a maximally entangled two-qubit target and overlap with its projector. The overlap is squared fidelity. The local extraction maps are deterministic quantum channels. They can depend on the implementation, but each party acts on its own system. For the main threshold neither party may send a message. The baseline $1/2$ is attainable by preparing a suitable product state.

## Where the question comes from

- [Bardyn, Liew, Massar, McKague and Scarani, 2009, Eqs. (18)–(20)](https://arxiv.org/pdf/0907.2170v2) distinguish the resources available during extraction. With classical communication their guarantee exceeds $1/2$ whenever $S>2$. Their construction makes the pair of local block labels known on both sides.
- [Kaniewski, 2016, Eq. (10)](https://arxiv.org/pdf/1604.08176v3) proves an affine guarantee with local channels. It becomes nontrivial above $U=(16+14\sqrt 2)/17$. This gives an upper bound on the unknown threshold.
- [Coopmans, 2017, ch. 4](https://eprints.illc.uva.nl/id/eprint/1539/1/MoL-2017-03.text.pdf) and [Coopmans, Kaniewski and Schaffner, 2019, sections V–VI](https://arxiv.org/pdf/1902.00870v4) address the obstruction at small violations. The 2019 paper gives a state scoring about 2.0014 with trivial extractability and explicitly leaves the threshold open.
- [Valcarce, Sekatski, Orsucci, Oudot, Bancal and Sangouard, 2020](https://doi.org/10.22331/q-2020-03-23-246) raise the lower bound. Their [score following Eq. (18) and parameters in Eq. (34)](https://arxiv.org/pdf/1910.04606v4) give $L=2+0.061(2\sqrt 2-2)$. Their discussion on pp. 6–7 explains the role of communication.
- [Bhavsar, Wooltorton and Bae, 2025, pp. 9–10, Eqs. (7)–(8)](https://arxiv.org/pdf/2505.06833v3) compare the local guarantee and the tight unrestricted LOCC curve in a device-independent certification setting. Their discussion identifies the unresolved optimum under local operations.

The width $U-L$ of this specific published benchmark is approximately 0.05528887910950. For comparison, the proposed v9 enclosure has outward-rounded width 0.00004442530603. Dividing the former by the latter gives about 1,244.54. This ratio compares interval widths only. Its interpretation depends on verification of the new bounds.

## What changes with one bit

Allowing one forward bit during extraction changes the set of channels. The question is whether a single binary message already suffices to beat the product baseline at every strict CHSH violation. The unrestricted LOCC result alone gives no such message budget. A positive answer would establish the threshold for this resource without determining the full optimal overlap curve. The bit is available only in the hypothetical extraction operation on a retained state. No message is allowed between the measurement devices during CHSH scoring.

Two superficially related tasks use different resources. [Márton et al., 2024](https://doi.org/10.1038/s41534-024-00874-1) study communication in a classical simulation of nonlocal correlations. [Goel, preprint of 13 December 2026](https://hexagonmath.org/pdf/2612.01805v1) studies many-round one-way distillation under a restriction on device memory. Neither comparison supplies the single-copy one-bit statement used here.

## Scope of the contribution

The CHSH part of [Open Quantum Problems N8](https://openquantumproblems.com/p/N8) asks for a full tight curve. Bounding its first departure from $1/2$ is partial progress. The exact threshold and the unrestricted curve remain unresolved in this work. [IQOQI problem 26.B](https://oqp.iqoqi.oeaw.ac.at/bell-inequalities-holding-for-all-quantum-states) concerns the existence of quantum violations of proper facet inequalities. Its [bipartite branch N17](https://openquantumproblems.com/p/N17) and questions about sizes of Kochen–Specker ray sets require separate arguments.

This is a targeted, AI-assisted literature comparison as of 29 December 2026. It cannot establish worldwide priority. Pointers to earlier or stronger results in the same model are welcome, especially with a theorem number, fidelity convention and exact communication budget.
