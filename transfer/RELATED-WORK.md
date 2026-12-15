# Weighted entropy in the matching paper

Bibliographic addendum · 15 December 2026 · [Matching paper](Matching-Codes.pdf) · [BibTeX](RELATED-WORK.bib)

Josh Alman, Baitian Li and Kevin Pratt already give the weighted entropy calculation used in Sections 4 and 10. See [The edge of the asymptotic spectrum of tensors, Proposition 4.2](https://arxiv.org/abs/2604.01386v2), printed page 33 of [version 2](https://arxiv.org/pdf/2604.01386v2#page=35), dated 27 September 2026.

## Dictionary between the statements

Remove isolated vertices. The diagonal cells of the matching decomposition support probability distributions with uniform marginals on the two sides. With decreasing ratios the support is block triangular. These are precisely the relevant hypotheses of Proposition 4.2.

| Alman, Li and Pratt | Matching paper |
| --- | --- |
| Support $\Phi\subseteq J\times K$ | Allowed edges of the bipartite graph |
| Diagonal blocks $J_i,K_i$ | Cells $U_i,V_i$ of sizes $a_i,b_i$ |
| Balanced diagonal support | Normalized matching property |
| Occupied cells $(u,v)$ satisfy $u\ge v$ | An edge from a left cell can go to the same or an earlier right cell |
| Strictly decreasing $\mu_i$ | Decreasing $a_i/b_i$ after grouping ties |
| $\theta=(\rho,1-\rho)$ | $t=\rho$ |

For a fixed $0\le t\le1$, put

$$
 F(t)=\sum_i a_i^t b_i^{1-t},\qquad p_i(t)=a_i^t b_i^{1-t}/F(t).
$$

The value in Proposition 4.2 is $\log_2 F(t)$ and a maximizing distribution puts mass $p_i(t)$ in each diagonal block, with uniform marginals there. The matching manuscript uses natural logarithms and specializes to a minimizer of $F$. Thus the weighted formula and the maximizing block masses should receive this earlier attribution.

That identity by itself does not construct an orbit, give the indexing algorithm or imply the later [divisor law](../orbits/). No claim of priority for these other results follows from this comparison. The [November paper on Euclidean geometry in the asymptotic spectrum](https://github.com/openai/math/tree/main/preprints/Euclidean-geometry-in-the-asymptotic-spectrum-of-tensors-November-24-2026) cites Alman, Li and Pratt. This citation does not establish a dependency between the orbit arguments and the Alpöge–Anonymous–Claude proofs.

This addendum accompanies version 1. The dated PDF, source, numbered references and checksums for that version remain intact.
