# Petrov’s balls conjecture for up to twelve participants

**Kirill Romashov research project · 26 December 2026 · Working paper 1.0**

[Version page](https://romashov-math.ruezhik.chatgpt.site/petrov/12/v1/) · [English paper](Petrov-12.pdf) · [Read online](Paper.md) · [Русская версия](Petrov-12-ru.pdf) · [BibTeX](Petrov-12.bib) · [Check log](logs/replay.log)

Suppose that each of n participants holds k balls and that each of k colours occurs n times. A single round of disjoint swaps should give every participant one ball of every colour. This paper gives a computer-assisted proof **for every distribution whenever min(n,k) ≤ 12**. The unrestricted conjecture remains open.

Theorem 2 is a separate labelling result for unequal degrees. For h equal to 5 or 7, a bipartite multigraph has twelve left vertices of degrees 12qᵢ + h and right vertices of degree 12. Label the edges with twelve labels. One can give each right vertex all labels exactly once, give each label multiplicity qᵢ or qᵢ + 1 at each left vertex i, and force three left vertices to have the same set of labels of higher multiplicity.

## How to check the work

Start with the flow criterion in Section 2 of the [English paper](Paper.md). For the passage to swaps see Section 9. A legal switch may depend on the pairing. Fixing an advantageous pairing and finding a switch would not establish the theorem. The checker demands an exit for **every** pairing assignment. The companion files are part of the proof.

Run these commands from the directory containing this README on GNU/Linux. Use GNU g++ with C++20 and libstdc++, Python 3.10 or later (tested with 3.12), Bash, xz and standard GNU utilities. No downloads or floating-point solvers are needed for validation. Keep assertions enabled.

~~~sh
sha256sum -c SHA256SUMS
bash 12/replay.sh roots
bash 12/replay.sh all
~~~

The shorter run checks just the terminal reduction and its auxiliary seven-row game. The decoder regenerates 4,218 roots and reports 4,218 verified, zero unresolved. It must reject a truncated certificate. The count 1,659,444 sums local bijection domain sizes, including repeated occurrences. It does not count complete assignments or distributions.

The full command also runs the structural searches and the earlier residue checks. Five lines starting with FAIL in the previous stage are deliberate mutation tests. They must be followed by “negative controls=5 PASS”, “PASS previous” and eventually “PASS all”. CPU times vary across machines. The [log](logs/replay.log) comes from an actual full run on the extracted set of proof dependencies. A log alone does not verify the proof.

| Stage | Mathematical role | Files to inspect |
|---|---|---|
| metric | Heavy-row cut obstructions, Section 4 | [Integer checker](12/dense/metric_check.py), four weight certificates |
| light | Sections 5–8 and Appendices A–C | [Residue five](12/light/Tri5.md), [seven with no heavy row](12/light/Tri70.md), [pair lemma](12/light/Pair7.md), paired.cpp and core.cpp |
| audit | Alternative implementations for delicate finite reductions | [Dense checks](12/dense/dense_alt.py), [paired search](12/light/paired_alt.md), [core search](12/light/core_audit.md), [seven-column search](12/light/tri70_alt.md) |
| roots | Residues 5 and 7 modulo 12 | [Root generator and decoder](12/roots/decode5.cpp), [joint constraints](12/roots/coupled5.inc), [compressed proof](12/roots/tri.xz) |
| previous | Cases through 11 and distance four at 12 | [Reduction and certificate format](previous/decode.md), [distance three](previous/three/README.md), [negative controls](previous/negative.py) |
| half | Residue six at 12 | [Three-row reduction](previous/TripleRows.md), [half residue](previous/Half.md), [remaining states](previous/Frontier.md) |

Use any stage name in place of all to isolate a check. The generator metric_gen.py is an optional search tool requiring SciPy and NumPy. Its outputs are checked by integer inequalities. The commands in this release supersede paths in earlier working notes.

## Reading the supporting proofs

The new argument appears in [English](Paper.md) and [Russian](12/Proof.md). Section 9 uses the following earlier technical notes, in Russian.

- [Switches and labellings](previous/decode.md), Sections 1–5 and 7. [Comparison of column heights](previous/Twelve5.md), Sections 2–3.
- [Repeated rows](previous/Twins.md), [the next-row distance](previous/Double.md), [two missing entries](previous/TwoMissing.md) and [the seven-row suffix](previous/Seven.md).
- [Half-residue structure](previous/Stripes.md), [simple case](previous/Simple.md), [TripleRows](previous/TripleRows.md), [Half](previous/Half.md) and [Frontier](previous/Frontier.md).

Theorem 2 excludes states with first-row multiplicity two from the new root set. The notes in Twelve5.md and decode.md retain the proof sections and their original numbering. Auxiliary search histories, unsuccessful approaches and obsolete route files are unnecessary for the proof and are omitted. The corrected bound in Lemma 3 is 18 − 5s in both language editions.

To typeset either paper, run XeLaTeX twice on its source in [tex](tex/). The fonts are IBM Plex Sans, Liberation Serif, DejaVu Sans Mono and Latin Modern Math.

## Credit and scope

Kirill Romashov initiated and directed this research project. OpenAI’s ChatGPT developed the arguments, code and text. This is a working paper without peer review. Independent program checks refer to separate implementations within the project. The full proof has not been formalized in a proof assistant. The optional [Lean files](previous/three/formal/) for distance three are copied from the earlier project release and cover only the steps described in its README.

The problem was [posed by Fedor Petrov](https://mathoverflow.net/questions/325477/resolution-of-multiple-edges). The notation and exception-matrix approach follow [Bogdanov, Petrov, Sadovnichiy and Ushakov, Conjecture 1 and Remark 4.1](https://arxiv.org/html/2603.18253v2). The bound stated in that remark is nine. Earlier project papers cover [ten participants](https://romashov-math.ruezhik.chatgpt.site/petrov/) and [residues ±3](https://romashov-math.ruezhik.chatgpt.site/combinatorics/Petrov-Three.pdf).

## Citation

Kirill Romashov research project. *Petrov’s balls conjecture for up to twelve participants*. Working paper 1.0, 26 December 2026. https://romashov-math.ruezhik.chatgpt.site/petrov/12/v1/

For the unequal-degree result cite Theorem 2. For the bound on the smaller side cite Theorem 1 and the verification bundle.

## Кратко по-русски

[Статья на русском языке](Petrov-12-ru.pdf) содержит доказательство для меньшей стороны до 12 включительно. В §2 дан критерий для фиксированной тройки. В §9 описан переход от разметки к обменам. Приложения и вспомогательные доказательства входят в комплект. Общая гипотеза остаётся открытой.

Из корня комплекта запустите три команды из начала этой инструкции. Первая сверяет контрольные суммы. Вторая проверяет заключительную часть доказательства для остатков 5 и 7. Третья заново выполняет все необходимые вычислительные этапы. Пять ожидаемых отказов относятся к умышленно испорченным примерам. Нормальное завершение обозначено строкой PASS all.
