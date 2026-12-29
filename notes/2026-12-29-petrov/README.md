# A single round of ball exchanges

Kirill Romashov · 29 December 2026 · Working papers, v1

[Explore the three deals in English](https://romashov-math.ruezhik.chatgpt.site/petrov/atlas/en/) · [По-русски](https://romashov-math.ruezhik.chatgpt.site/petrov/atlas/) · [Reader, 60 pages](Petrov-Reader.pdf) · [Full verification package](Petrov-Preprints-v1.zip)

Suppose n owners each have k balls, with exactly n balls of each of k colours. Can each owner get one of every colour in one round of disjoint swaps? A ball can stay put or participate in one pair. **The general conjecture remains open in this work.**

The collection studies both the original exchange problem and an auxiliary scheduling question suggested by [Fedor Petrov’s proof for the Higgins problem](https://mathoverflow.net/a/515591). A cyclic interval schedule puts balls in slots on a circle of any integral length, with distinct consecutive slots at each owner and at each colour. The spectrum consists of the positive integers s for which replacing every ball by s copies admits such a schedule.

## One change to a deal can change its entire spectrum

In a family of deals, changing two balls takes the spectrum from empty to exactly the positive even integers. Another such exchange takes it to all positive integers. The set of colours present at each owner is unchanged. The original, unscaled one-round exchange problem is solvable in every case. The first example has 119 owners and 51 colours. The three inputs are compared separately, with no preliminary swaps counted towards a solution. [English specification, formulas and proof checks](Petrov-Preprints-v1/transition/README.md).

## Six working papers

1. [Two exchanges, three spectra](Petrov-Preprints-v1/transition/Petrov-Transition.pdf) · RU, 2 pp. A parametric construction and a direct one-round argument. The supplementary Hall check gives another route to the two exclusions.
2. [Swaps without interval weights](Petrov-Preprints-v1/brief/Petrov-Intervals.pdf) · RU, 1 p. A 30 × 6 deal has an explicit 72-swap solution although its multiplicities preclude a cyclic interval schedule.
3. [Merging into one cycle](Petrov-Preprints-v1/brief/Petrov-Cycle.pdf) · RU, 1 p. A switching argument makes the exceptional graph in Lemma 3.5 of the original paper connected for degree at least two. At degree two this yields one cycle and a method for pairing different groups.
4. [Multiplicities and cyclic interval edge colourings](Petrov-Preprints-v1/spectra/Petrov-Spectra.pdf) · RU, 19 pp. For a nonnegative integer 7 × 3 matrix with row sums 3k and column sums 7k, k positive, the spectrum is nonempty exactly when it contains 2. If any odd scale is feasible, the first is at most 55 and every greater odd scale is feasible. No sharpness is claimed for 55. This computer-assisted argument uses exact Hilbert basis computations in Normaliz. The more restricted criterion of Theorem 1 does not require Normaliz.
5. [A smallest-order biregular bipartite multigraph without a cyclic interval edge colouring](Petrov-Preprints-v1/ten/Petrov-Ten.pdf) · EN, 9 pp. The minimum order is ten in the positive-degree multigraph class. The bound concerns vertices. The note also gives an exact threshold for one infinite family.
6. [Residue four and a reduction to bounded blocks](Petrov-Preprints-v1/blocks/Petrov-Blocks.pdf) · RU, 27 pp. The exchange problem is certified for 13 owners whenever the colour count is 4 or 9 modulo 13, and for transposed instances. A decomposition theorem reduces a sufficient auxiliary switching problem to bounded orders for each fixed residual degree. The general symmetrization step remains open.

## Reproduction

The ZIP is self-contained with respect to the research files. It includes the 17 MB text certificate for 13 owners, which is distributed inside the archive only. From this directory unpack into a fresh location and verify the checksums.

~~~sh
python3 -m zipfile -e Petrov-Preprints-v1.zip replay
cd replay/Petrov-Preprints-v1
sha256sum -c SHA256SUMS
python3 -B transition/check_transition.py
python3 -B transition/hall_family.py
python3 -B brief/check_intervals.py
python3 -B brief/check_cycle.py
bash ten/check.sh
bash blocks/check.sh --negative
~~~

For the global doubling and odd-scale checks, use a Python environment with the pinned packages in [spectra/requirements.txt](Petrov-Preprints-v1/spectra/requirements.txt), then run the following from the extracted directory.

~~~sh
cd spectra
python3 -m pip install -r requirements.txt
bash CheckFinal.sh
~~~

The transition scripts require only Python 3.10+ and the supplied sibling folders. The larger checks use C++17 or additional packages as described in their guides. [The spectrum log](Petrov-Preprints-v1/spectra/TEST.log) records the expected output. The [Russian overview](Petrov-Preprints-v1/README.md) links to the individual checks.

[Original question](https://mathoverflow.net/questions/325477/resolution-of-multiple-edges) · [Bogdanov, Petrov, Sadovnichiy and Ushakov, Conjecture 1](https://arxiv.org/abs/2603.18253v2) · [Asratian, Casselgren and Petrosyan, Proposition 5.2](https://arxiv.org/abs/1606.09389).

Kirill Romashov set the research questions and directions. ChatGPT developed the mathematical arguments, text, programs and computational checks. These are working manuscripts without external peer review. No priority claim is made.
