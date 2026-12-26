# Three problems in combinatorics

**Kirill Romashov research project · 26 December 2026 · Working papers, version 1**

[Read the overview and use the calculator](https://romashov-math.ruezhik.chatgpt.site/combinatorics/) · [Обзор на русском](https://romashov-math.ruezhik.chatgpt.site/ru/combinatorics/) · [Download all three papers, proofs and checks](https://romashov-math.ruezhik.chatgpt.site/combinatorics/Combinatorics-26.zip)

Kirill Romashov set the research questions and directed the project. ChatGPT developed the proofs, code and exposition. These preprints have not been independently peer reviewed. Each directory includes a complete argument, its dependencies and a statement of what Lean checks.

## 1. Disjoint swaps in Petrov's problem

[Read the proof](petrov/) · [PDF](petrov/Petrov-Three.pdf) · [Certificate](petrov/local.cert) · [Independent checker](petrov/local_check.py)

Suppose each of $n$ people holds $k$ balls, and each of $k$ colors occurs $n$ times. The goal is to leave each person with one ball of every color in one round of disjoint swaps. The paper proves this for $k\equiv \pm 3\pmod n$, including the transposed cases.

The main step is a reduction to a walk on five states. The length of the walk is unbounded. The local argument requires 18 games of constant size. A checker examines 113 moves and 550 pairings. The proof of the reduction and of the induction connecting the games is in the text. [The general conjecture](https://arxiv.org/abs/2603.18253) remains open.

## 2. Many factorizations with base-four digits 2 and 3

[Read the proof](products/) · [PDF](products/Digit-Products-V.pdf) · [Examples](products/radices.json) · [Integer checks](products/radices.py)

Count distinct unordered pairs of length-$k$ words over the digits 2 and 3 whose base-four values have a specified product. The largest multiplicity satisfies $M(k)\ge k^{\rho-o(1)}$ for every sufficiently large $k$, where $\zeta(\rho)=2$ and $\rho=1.728647\ldots$. The paper separately bounds how many different products have at least $j$ representations. The example in §8.1 exhibits four distinct products with at least 24 representations each. The order of the unrestricted maximum is open.

## 3. Infinite seeds for transitive matching codes

[Read the proof](orbits/) · [PDF](orbits/Orbit-Seeds.pdf) · [Exact algorithm](orbits/packages.py) · [Calculator](https://romashov-math.ruezhik.chatgpt.site/combinatorics/#calculator)

For the graph class G′, the paper gives the exact minimum number of infinite words whose literal prefixes suffice to attain the optimum transitive-orbit rate up to a vanishing loss at every length. The group may vary with length. Each projection must recover the message. For six centers and 96 leaves per center, four words suffice and three are impossible. The result uses the additional position-transitivity requirement of this model.

## Reproduction

Run from the directory containing this file. No network access is needed once the tools are installed.

~~~bash
bash check.sh python
bash check.sh rebuild
bash check.sh lean
~~~

Python 3.10 or later with the standard library suffices for the first command. The second uses a C++17 compiler and Python to reproduce the swap certificate and the 18 game proof files byte for byte. The third uses Lean 4.19.0 with its standard library. Run all three with `bash check.sh all`. Validate the file manifest with `shasum -a 256 -c SHA256SUMS`.

The [verification record](verification/) includes the results from these three stages. Lean checks the local games and a conditional descent lemma for swaps, the arithmetic of mixed radices, overlap and weights for products, and the interval lemma for the seed algorithm. The complete theorems also use the mathematical arguments in the papers.

For a citation, use the individual paper title, the Kirill Romashov research project, the version and date, and its GitHub permalink. Each manuscript records the contribution of ChatGPT.

