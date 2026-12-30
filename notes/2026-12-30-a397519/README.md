# Shannon’s binary knight · 30 December 2026

**The permutation conjecture remains open.** These are unrefereed working papers on [OEIS A397519](https://oeis.org/A397519). Kirill Romashov initiated and directed the project. OpenAI’s ChatGPT developed the mathematical arguments, software, exposition and internal audit. This release reports no external validation of the proposed power gain.

[По-русски](README-RU.md) · [Dependencies and changes](Dependencies.md) · [Verification](Verification.md) · [Bibliography](References.md) · [Index](index.json) · [Previous release](../2026-12-26/)

## Reading order

| Paper | Scope | Source |
|---|---|---|
| [Uniform bounds for the binary knight](papers/Uniform.pdf) | Sharp constant for the one-parity family, first release and eventual polynomiality at fixed weight | [Markdown](papers/Uniform.md) |
| [A proposed power gain for the binary knight](papers/Power.pdf) | Theorem 20, corrections and logarithmic density of good cutoffs assuming (65) | [Markdown](papers/Power.md) |
| [Transport, recurrence and the cost of short neighbours](papers/Technical.pdf) | Detailed arguments, with the original numbering and specified omissions | [Markdown](papers/Technical.md) |
| [The cost of a single neighbour](papers/Neighbour.pdf) | Theorem 28, sharpness in a static model and a necessary bound on actual visits | [Markdown](papers/Neighbour.md) |

## What changes

Let $D(X)$ count the distinct integers below $X$ ever visited. The [one-parity theorem](../../parity/one-parity.pdf) gives a family whose counting function has lower limit $\sqrt{363/20}$ after division by $\sqrt X$. Consequently $D(X)\ge\sqrt{363/20}\sqrt X-O(\log X)$ uniformly. This count does not depend on Theorem 20.

The proposed improvement is $D(X)\ge X^{1/2+\epsilon}$ for arbitrarily large $X$ with one absolute $\epsilon>0$. No numerical value is claimed. The stronger block statement (65) would give positive lower logarithmic density of those cutoffs. The history estimates before (74) and uniform admissibility of auxiliary edits in (50)–(72) deserve independent review. The [Lean sources](formal/) cover separate lemmas. They do not prove this asymptotic statement.

If all separated alternating marker chains recur, the two-output argument gives a uniform exponent strictly between $0.655759353972652$ and $0.655759353972653$. The hypothesis is open. Positive natural density and bounded recurrent obstruction are also open.

## Record of the release

The [December 26 collection](../2026-12-26/) remains available. New material here includes selected [R2 sources](R2/), the R3 papers, an audit correction to representative selection, a clarification of physical distances in the two edits, new deductions and [finite checks](checks/). The public selection excludes the separate study of compression and the associated files. No third-party correspondence or research archives are required to read the four papers. For the long history estimates follow the references to the earlier public sources.

[SHA-256 manifest](SHA256SUMS) · [Build script](papers/build.sh)

