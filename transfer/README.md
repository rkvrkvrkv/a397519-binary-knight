# Disjoint swaps and matching codes

**Two working papers from the Kirill Romashov research project · 13 December 2026 · version 1**

[Summary in Russian](Two-Problems-RU.pdf) · [Interactive examples](https://romashov-math.ruezhik.chatgpt.site/) · [Verification package](A397519-Transfer-Verification.zip?raw=true) · [Checksums](SHA256SUMS)

These are independent follow-ups to the [binary matching study](../beyond/). Both manuscripts are open for review. Kirill Romashov initiated the project and set its direction. OpenAI’s ChatGPT developed the arguments, code and exposition. External review and priority remain to be established.

## Petrov’s balls conjecture

[Paper, 10 pages](Petrov-Swaps.pdf) · [LaTeX](Petrov-Swaps.tex) · [BibTeX](Petrov-Swaps.bib) · [Problem](https://mathoverflow.net/questions/325477/resolution-of-multiple-edges) · [Bogdanov et al., Remark 4.1](https://arxiv.org/abs/2603.18253v2)

There are $n$ people with $k$ balls each, and $k$ colours with $n$ balls each. Can one round of disjoint swaps give every person one ball of every colour?

The paper gives a computer-assisted proof when $\min(n,k)\le 10$. It also treats $11\le n\le15$ with $k\equiv \pm 3\pmod n$, including the transposed cases. The general conjecture remains open. Remark 4.1 in the linked paper records the bound of nine.

The key question for a reviewer is in Section 2. A two-column switch induces a pairing of exclusive rows that depends on the original balls. The certificate must work for **every** such pairing, although the subset chosen for exchange can depend on the pairing.

| Scope | Check |
| --- | --- |
| Ten participants | 724,010 inequivalent matrices for the three nontrivial distances to a multiple of ten |
| Fifteen participants, distance three | 3,504 extremal candidates and 46,270 verified moves |
| Worked example | 64 disjoint swaps among 150 balls, with 22 fixed |

The matrix count is finite even though the number of colours is unbounded. The worked example illustrates the result. The proof uses the switching argument and the certificates.

## Ahlswede and Cai’s matching channels

**15 December 2026.** See the [bibliographic addendum for Sections 4 and 10](RELATED-WORK.md) and its [BibTeX entry](RELATED-WORK.bib). Proposition 4.2 of Alman, Li and Pratt already gives the weighted block formula. The original paper and verification archive retain their original contents.

[Paper, 12 pages](Matching-Codes.pdf) · [LaTeX](Matching-Codes.tex) · [BibTeX](Matching-Codes.bib) · [Problem 2, Section VIII.A, p. 551](https://www.math.uni-bielefeld.de/ahlswede/homepage/public/133.pdf#page=10)

For a fixed finite bipartite graph, a matching in its tensor power is a set of allowed pairs of words in which either word determines the message.

- **Theorem A.** A sequence of single orbits under simultaneous coordinate permutations achieves matching capacity asymptotically. The permutation group may depend on the length. Start with a short matching of six pairs. Permute its six blocks together and either word identifies each of the 720 orders.
- **Theorem B.** A separate polynomial-time algorithm for a fixed graph indexes an exact maximum matching at each length. It has no single-orbit requirement.

The model is a deterministic matching channel. The general question for noisy channels is outside the scope of these results. The proof of Theorem A occupies Sections 1–2 and can be assessed separately from the exact indexing algorithm.

## Reproduce the checks

From this directory on Linux, using Python 3.10+ and a C++17 compiler with GCC or Clang bit-count intrinsics, run the following commands. The tests run offline and do not require third-party Python packages. Use normal Python with assertions enabled.

```sh
sha256sum -c SHA256SUMS
python3 -m zipfile -e A397519-Transfer-Verification.zip verification
cd verification
sha256sum -c SHA256SUMS
sh run.sh > actual.log && diff -u REPLAY.log actual.log
```

To test just the coding construction, run `python3 check_products.py` in the extracted directory. For a single matrix table, use the commands in the extracted README. Full enumeration takes several minutes. [Reference output](REPLAY.log) · [Additional nauty checks on the full-class tables](SECOND.log) · [Source files for inspection](src/)

## Additional tests in this repository

Run `python3 src/extra_checks.py` from this directory. The script compares the exact matching size with a direct augmenting-path search on the tensor square of **all 65,535 nonempty supports on 4 × 4 vertices**. It checks every length-two word on each side for 1,111 of them, including words that must be rejected. It also checks both projections of every message in 136 sample orbit codes. [Expected output](EXTRA.log)

These additional tests sit alongside the unchanged version 1 archive. The recursive reference code in `products.py` can hit Python's recursion limit on long words, even for one edge at length 1,000. The complexity bound in Theorem B concerns the algorithm for fixed support. The reference code is intended for small instances.

## What would help

Corrections, independent implementations, and earlier references are welcome in [Issues](https://github.com/rkvrkvrkv/a397519-binary-knight/issues). Please identify the paper, section, and exact claim. For a failed replay, include the command, compiler version, and first failing case. The original A397519 permutation question remains open in these papers.
