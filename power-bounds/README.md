# Power bounds and mixed zeros in the binary knight sequence

**Research preprint for independent review** · 13 December 2026 · [OEIS A397519](https://oeis.org/A397519)

[Paper, 34 pages](A397519-results.pdf) · [LaTeX source](A397519-results.tex) · [Results in Russian](RESULTS-RU.md) · [Check output](CHECKS.txt) · [Prior publication](../uniform-bounds/README.md)

Kirill Romashov initiated and directed this research. OpenAI's ChatGPT developed the arguments, code and exposition. The conjecture that every nonnegative integer appears remains open in this work.

## The new bounds

Number positions from zero on the right, and count rows starting at zero. A free position permits a zero given the two preceding rows. An actual zero is one that appears in the chosen word. A pair means that both sites occur in the same row.

| Statement | Bound | Where to check |
|---|---|---|
| Actual rows containing at least one of the pairs 01, 03, 12, 14 | At least $N^\beta$ among the first $N$ rows for some fixed $\beta>0$ and all large $N$ | §§1–12, Appendix A |
| Actual rows after dropping 03 from this test | $\Omega(\log\log N)$ | §§12–12A |
| First change of parity in a window of width $w$ after index $2^w$, for the construction in §13 | At most $2^{Cw\log_2 w}$ for sufficiently large $w$ | §13 |
| Rows with zeros of both parities, anywhere | Lower limiting proportion at least $1/46$ | Appendix B1–B3 |
| Rows with two zeros at distance 1 or 3, anywhere | Lower limiting proportion at least $1/240000$ | Appendix B4–B6 |
| First index of $m$ with zeros in positions of one parity and span bounded by $D$ | $O_D(m^\alpha)$ with $\alpha<0.9371$ | Appendix C |

In particular, at least one of these three families occurs in its entirety, with the **same choice for all exponents**.

- $2^r-4$ for every $r\ge3$
- $2^r-7$ for every $r\ge4$
- $2^r-19$ for every $r\ge6$

We have no identification of the guaranteed family. The exponent in the first row is existential. The sublinear upper bound for one zero is uniform in its position. Neither exponent is a fit to a computed prefix.

Sections 14–16 also give a local implication. Without the specified exceptional masks, simultaneous freedom at 2 and 4 starts exact alternation between the free masks 024 and 13 on the lowest five sites. Section 16 gives a quantitative alternative for logarithmically growing windows.

## Two points for independent review

1. **Counting reverse images.** In §§8–10 the input can choose which blocks to edit. The proof charges the choices to blocks with few clean markers in the output. Please check the bound on their exponential moment for arbitrary unions of intervals and its use in the repeated Hölder estimate.
2. **Greedy list order.** Appendix A tests two triples of consecutive words. Please check the possible earlier use of each successor, particularly at low even-list counters 2 and 5, and the bound of seven charges to one discarded turn.

For the other results, the critical steps are the first forbidden mask in §12A, the shortening at the leading end in Appendix B and the treatment of short successor rows in Appendix C. Report counterexamples, corrections or prior references in [Issues](https://github.com/rkvrkvrkv/a397519-binary-knight/issues). A useful counterexample specifies the section, the proposed implication, and the masks or words that violate it.

## Reproduce the checks

Use Python 3.10 or later with the standard library, from this directory. No network access is required.

~~~sh
python3 verify.py
sha256sum -c SHA256SUMS
~~~

The [runner](verify.py) invokes eleven scripts. The [gap tests](checks/gaps.py), the [low-column graph](checks/mixed.py) and the [rational enclosure](checks/fibonacci.py) supply finite parts of the proofs. A [second graph implementation](checks/components.py) computes strongly connected components with ordinary sets. The runner compares a SHA-256 digest of all cyclic vertices across the two implementations.

The remaining tests check constructions and finite instances. The [prefix generator](checks/prefix.py) compares a direct sieve with a greedy cursor for 10,001 terms and a recorded digest of [OEIS data](https://oeis.org/A397519/b397519.txt). It extends the cursor computation to a million terms. The four-pair union occurs in 196,872 rows, with overlaps counted once. Prefix counts are illustrations. No program verifies the analytic proof or proves surjectivity.

To compile the PDF use a standard TeX Live installation with Latin Modern, microtype and TikZ. Run the following twice.

~~~sh
pdflatex -halt-on-error A397519-results.tex
~~~

## Relation to the public discussion

The previous [uniform bounds](../uniform-bounds) proved a linear first-occurrence bound for a single zero and growth faster than every power of the logarithm for a union of eight mixed pairs. The new paper includes all mathematical inputs needed for the stronger conclusions above.

We credit @brennanmceachran for the local first-change argument, its Lean lemma and the many-seed construction in [Left to Solve notes 2469154–2469156](https://lefttosolve.com/api/desk/board?problem=oeis-a397519&since=2469153). Section 13 substitutes the new power lower bound into that argument, improving the previous upper endpoint $2^{Cw(\log_2 w)^2}$. The exceptional site may still depend on the width. The paper gives additional credits on page 34.

Even the special case of [H1](https://lefttosolve.com/p/oeis-a397519.R1.H1) asking for infinitely many joint openings of sites 0 and 1 is unresolved here. The work is a partial result and has no full Lean verification.
