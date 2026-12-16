# Single permutation orbits and overlapping covers

**Kirill Romashov research project · 17 December 2026 · Research notes for independent review**

Can a high-rate code evade a single-orbit converse by covering the same words several times? [One page](overlap/Orbit-Overlap.pdf) gives a negative answer. For a binary symmetric channel, [the converse direction](overlap/Orbit-Transfer.pdf) gives a way to turn an orbit into a large code even when its decoding probability is already small.

[Proof dependencies and limitations](REVIEW.md) · [Reproduce the checks](REPRODUCE.md) · [BibTeX](CITATIONS.bib) · [File hashes](SHA256SUMS)

## Start with the two inequalities

Let $U$ consist of distinct, equiprobable words. Every covering orbit must lie inside $U$. On a finite memoryless channel, write $S_n(r)$ for the best single-orbit probability of correct decoding at rate at least $r$ bits. If $U$ has rate $R$ and the orbits cover each word to total weight at least one, with total nonnegative weight $M$, then

$$
P_c(U) \le S_n(r)+ M 2^{-n(R-r)} .
$$

Break maximum-likelihood ties uniformly. Removing competitors cannot reduce the success of the transmitted word. On a single orbit that success is constant by symmetry. Count only those words that belong exclusively to small orbits. This proves the extension of Corollary 1 requested in [Mergen, Section VII, item 3](https://www.gokhanmergen.com/agentic-information-theory/papers/orbital-codes-bsc-converse.pdf#page=27), assuming his Theorem 1. No exponential hypothesis is used.

For a BSC with $0<p<1/2$, let $B_N(R,\mu)$ maximize success at rate at least $R$ using at most $2^{N\mu}$ orbits. Each may use its own group. Let $B_N^{\mathrm{frac}}$ allow this mass as a fractional budget. Write $n=\lfloor N/2\rfloor$, $r=R-\mu$. For all sufficiently large $N$, uniformly in $0\le\mu\le R\le C$ and $\eta>0$, our second argument gives

$$
\tfrac14 S_n(r+4/n)^2 \le B_N(R,\mu) \le B_N^{\mathrm{frac}}(R,\mu)
\le S_N(r-\eta)+2^{-N\eta}.
$$

The lower bound pairs an orbit with its bitwise complement, then samples coordinate permutations. It uses positive association of two events in the noise bits. At $p=0.1$, $N\ge2048$ suffices. The construction permits distinct conjugate groups. It does not imply the same bound for one prescribed group.

## Four questions in Section VII

| Question | Results to examine | Remaining limitation |
| --- | --- | --- |
| 1 · Single-orbit capacity and number of orbits | [Count](count/Orbit-Count.pdf), [Bridge](boundary/Orbit-Bridge.pdf), [Kernel](structure/Orbit-Kernel.pdf), [Frontier](structure/Orbit-Frontier.pdf) | Exact formulas for classes, bounds for all groups. Both unrestricted values remain open. |
| 2 · Finite memoryless channels | [DMC](channel/Orbit-DMC.pdf), [Local exponent](local/Orbit-Local-Exponent.pdf) | The principal unrestricted-group gap uses positive capacity and pairwise intersecting output supports. Sections 27–29 give further cases. The full classification remains open. |
| 3 · Overlaps and decay | [Overlap](overlap/Orbit-Overlap.pdf), [Transfer](overlap/Orbit-Transfer.pdf), [Decay](boundary/Orbit-Decay.pdf), [Amplification](channel/Orbit-Amplification.pdf) | The cover argument is independent of the decay estimates. The unrestricted sharp power at general fixed rates below capacity remains open. |
| 4 · Formalization | [Finite checks](REPRODUCE.md) | No end-to-end Lean proof of Mergen’s theorem or of this collection is supplied. |

## Three short proofs

- [Two pages on amplification](channel/Orbit-Two-Pages.pdf) show how to improve success $n^{-o(1)}$ to reliability by a subgroup of index $e^{o(n)}$ on a full-support finite channel.
- [Two pages on the common subgroup](structure/Orbit-Common-Subgroup.pdf) isolate a finite lemma on chief factors and weighted entropy. Its index bound concerns the effective action.
- [One page on the loss of 25 bits](channel/Orbit-25-Bits.pdf) gives an existence certificate in a chosen finite code. The longer amplification paper also certifies an explicit matrix.

## An example where the group convention matters

At crossover $0.1$, for **abelian groups**, one common group at capacity costs roughly $0.2127253152$ bits of orbit count per position. Choosing a separate abelian group for each orbit costs $0.1539627118$. The difference is approximately $0.0587626034$. See [Transfer, page 4](overlap/Orbit-Transfer.pdf#page=4) and the [integer certificate](structure/certificate.txt). The abelian single-orbit triple result is credited to the earlier [project log](https://www.gokhanmergen.com/agentic-information-theory/problems/orbital-codes-capacity.html).

For **unrestricted groups**, the proposed intervals at this crossover are $0.37704169\le C_{\rm orb}<0.517615$ and $0.06469\le\mu^*\le0.21272532$ bits per position. The nontrivial converse endpoints depend on the reduction in Kernel and the estimates in Frontier. They are separate from the elementary cover result.

## Earlier papers

The [initial deterministic matching paper](../../transfer/Matching-Codes.pdf) is accompanied by a [bibliographic addendum](../../transfer/RELATED-WORK.md) crediting Alman, Li and Pratt for the weighted entropy calculation. The [fixed generators](../Orbit-Answer-EN.pdf) and [divisor law](../Orbit-Divisor-Law.pdf) deal with position transitivity across lengths. [Correct decoding for a single permutation orbit](../Orbit-Success.pdf) concerns noisy channels. Please keep the original version identifiers when citing these papers.

Kirill Romashov initiated and directed this research. OpenAI’s ChatGPT developed the arguments, code and drafts. The manuscripts are unrefereed. The computations test finite claims and numerical steps. This collection makes no claim of priority. When reporting an issue, please give the paper, page, precise hypothesis and failing step or example.
